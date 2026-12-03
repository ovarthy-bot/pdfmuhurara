(function () {
'use strict';
var MAX = 500, CHUNK = 20000, CONC = 16;
var $ = function (id) { return document.getElementById(id); };
var $q = $('q'), $list = $('list'), $status = $('status'), $info = $('info'), $pick = $('pick'),
    $rescan = $('rescan'), $sub = $('sub'), $listbtn = $('listbtn'), $stop = $('stop'), $listfile = $('listfile'),
    $exportbtn = $('exportbtn'), $importbtn = $('importbtn'), $idxfile = $('idxfile'), $prefix = $('prefix'),
    $dbcreate = $('dbcreate'), $dbopen = $('dbopen'), $dbload = $('dbload'), $dbadd = $('dbadd'), $dbaddsub = $('dbaddsub');

// Türkçe karakterleri ve büyük/küçük harfi yok sayan, uzunluğu değiştirmeyen normalizasyon
var MAP = { 'İ':'i','ı':'i','Ş':'s','ş':'s','Ğ':'g','ğ':'g','Ü':'u','ü':'u','Ö':'o','ö':'o','Ç':'c','ç':'c' };
var RE = /[İıŞşĞğÜüÖöÇç]/g;
function norm(s) { return s.replace(RE, function (m) { return MAP[m]; }).toLowerCase(); }
function esc(s) { return s.replace(/[&<>"]/g, function (c) { return { '&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;' }[c]; }); }
function fmt(n) { return n.toLocaleString('tr-TR'); }
function tick() { return new Promise(function (r) { setTimeout(r, 0); }); }

// ---- İndeks deposu: parçalı (chunk) yapı; yollar bir kez saklanır, dosyalar klasör numarasına bağlanır ----
function Store(mode) { this.mode = mode; this.dirs = []; this.chunks = []; this.cur = null; this.total = 0; this.rootName = ''; }
Store.prototype.addDir = function (p) { this.dirs.push(p); return this.dirs.length - 1; };
Store.prototype.add = function (name, dir, key) {
  var c = this.cur;
  if (!c || c.names.length >= CHUNK) { c = { names: [], keys: [], dir: [] }; this.chunks.push(c); this.cur = c; }
  c.names.push(name); c.keys.push(key || norm(name)); c.dir.push(dir); this.total++;
};
function copyExcluding(S, prefix) {
  var N = new Store('fs'); N.dirs = S.dirs.slice(); N.rootName = S.rootName;
  var skip = S.dirs.map(function (p) { return p.indexOf(prefix) === 0; });
  S.chunks.forEach(function (c) {
    for (var i = 0; i < c.names.length; i++) if (!skip[c.dir[i]]) N.add(c.names[i], c.dir[i], c.keys[i]);
  });
  return N;
}

var view = new Store('fs'), rootH = null, busy = false, ctl = null, first = null, prefix = '', dbH = null, dbReady = false;

// ---- IndexedDB (kalıcı indeks + ana klasör tutamacı) ----
var dbp;
function db() {
  return dbp || (dbp = new Promise(function (res, rej) {
    var r = indexedDB.open('pdfmuhurara', 1);
    r.onupgradeneeded = function () { r.result.createObjectStore('kv'); r.result.createObjectStore('h'); };
    r.onsuccess = function () { res(r.result); };
    r.onerror = function () { rej(r.error); };
  }));
}
function tx(store, mode, fn) {
  return db().then(function (d) {
    return new Promise(function (res, rej) {
      var t = d.transaction(store, mode), r = fn(t.objectStore(store));
      t.oncomplete = function () { res(r && r.result); };
      t.onerror = t.onabort = function () { rej(t.error); };
    });
  });
}
async function saveStore(S, partial) {
  await tx('kv', 'readwrite', function (o) { o.clear(); });
  for (var i = 0; i < S.chunks.length; i++) {
    var c = S.chunks[i];
    await tx('kv', 'readwrite', function (o) { o.put({ names: c.names, dir: Int32Array.from(c.dir) }, 'c' + i); });
  }
  await tx('kv', 'readwrite', function (o) {
    o.put(S.dirs, 'dirs');
    o.put({ mode: S.mode, rootName: S.rootName, total: S.total, chunks: S.chunks.length, partial: !!partial, at: Date.now() }, 'meta');
  });
}
async function loadStore() {
  var meta = await tx('kv', 'readonly', function (o) { return o.get('meta'); });
  if (!meta) return null;
  var S = new Store(meta.mode); S.rootName = meta.rootName; S.meta = meta;
  S.dirs = await tx('kv', 'readonly', function (o) { return o.get('dirs'); });
  for (var i = 0; i < meta.chunks; i++) {
    var r = await tx('kv', 'readonly', function (o) { return o.get('c' + i); });
    var keys = new Array(r.names.length);
    for (var j = 0; j < keys.length; j++) keys[j] = norm(r.names[j]);
    S.chunks.push({ names: r.names, keys: keys, dir: r.dir }); S.total += keys.length;
    if (i % 5 === 0) { $status.textContent = 'İndeks yükleniyor… ' + fmt(S.total); await tick(); }
  }
  return S;
}
async function ensureRoot() {
  if (!rootH) rootH = await tx('h', 'readonly', function (o) { return o.get('root'); });
  if (!rootH) return null;
  try {
    if ((await rootH.queryPermission({ mode: 'read' })) !== 'granted' &&
        (await rootH.requestPermission({ mode: 'read' })) !== 'granted') return null;
  } catch (e) { return null; }
  return rootH;
}

// ---- Paralel klasör tarama: yalnızca dosya adları okunur ----
async function scan(start, basePath, S, c, diff) {
  var queue = [{ h: start, path: basePath }], active = 0;
  await new Promise(function (resolve) {
    function pump() {
      while (!c.cancel && active < CONC && queue.length) {
        active++;
        list(queue.pop()).catch(function () {}).then(function () { active--; pump(); });
      }
      if (active === 0 && (c.cancel || !queue.length)) resolve();
    }
    async function list(job) {
      var idx = -1, known = null;
      if (diff) { // bu klasör indekste varsa, yalnızca olmayan dosyalar eklenir
        var di = diff.dirIndex.get(job.path);
        if (di !== undefined) {
          idx = di; known = new Set();
          var refs = diff.perDir[di];
          if (refs) for (var q = 0; q < refs.length; q++) known.add(S.chunks[refs[q] >> 16].names[refs[q] & 65535]);
        }
      }
      for await (var e of job.h.values()) {
        if (c.cancel) break;
        if (e.kind === 'directory') { queue.push({ h: e, path: job.path + e.name + '/' }); pump(); }
        else if (e.name.length > 4 && e.name.slice(-4).toLowerCase() === '.pdf') {
          if (known && known.has(e.name)) continue;
          if (idx < 0) { idx = S.addDir(job.path); if (diff) diff.dirIndex.set(job.path, idx); }
          S.add(e.name, idx);
          if (diff) diff.lines.push(idx + '\t' + e.name);
        }
      }
    }
    pump();
  });
}

function setUi() {
  $stop.style.display = busy ? '' : 'none';
  $pick.disabled = $listbtn.disabled = $importbtn.disabled = $dbcreate.disabled = $dbopen.disabled = busy;
  var dbOn = dbReady && !busy;
  $dbadd.style.display = $dbaddsub.style.display = (dbOn && view.mode === 'fs') ? '' : 'none';
  $dbload.style.display = (dbH && !dbReady && !busy) ? '' : 'none';
  $rescan.textContent = dbReady ? 'Baştan tara (dosyayı yeniden yaz)' : 'Yeniden tara';
  $exportbtn.style.display = (!busy && view.total > 0) ? '' : 'none';
  $rescan.style.display = $sub.style.display = (!busy && view.mode === 'fs' && view.total > 0) ? '' : 'none';
}
function progress(S, live) {
  $status.textContent = 'Taranıyor… ' + fmt(S.total) + ' PDF bulundu (' + fmt(S.dirs.length) + ' klasör)' +
    (live ? ' — bulunanlar üzerinde arayabilirsiniz.' : ' — arama şimdilik eski indeks üzerinde yapılıyor.');
}

async function runScan(o) {
  busy = true; ctl = { cancel: false };
  var S = o.init || new Store('fs'); S.rootName = o.rootName;
  var live = view.total === 0; if (live) view = S;
  setUi();
  var timer = setInterval(function () { progress(S, live); if (live && $q.value) render(); }, 500);
  try { await scan(o.start, o.basePath, S, ctl); } catch (e) { $status.textContent = 'Tarama hatası: ' + e.message; }
  clearInterval(timer);
  var cancelled = ctl.cancel; busy = false;
  if (cancelled && !live) { $status.textContent = 'Tarama iptal edildi, eski indeks korunuyor.'; setUi(); return; }
  view = S; setUi(); render();
  var msg = (cancelled ? 'Tarama durduruldu: ' : 'Tarama tamamlandı: ') + fmt(S.total) + ' PDF';
  $status.textContent = msg + ' — kaydediliyor…';
  try { await persist(S, cancelled); $status.textContent = msg + ' (kaydedildi).'; }
  catch (e) { $status.textContent = msg + ' (kaydedilemedi: ' + e.message + ')'; }
}

async function pickFull() {
  if (busy) return;
  if (!window.showDirectoryPicker) { alert('Bu özellik Chrome veya Edge gerektirir.'); return; }
  var h; try { h = await window.showDirectoryPicker({ mode: 'read' }); } catch (e) { return; }
  if (!okOverwrite()) return;
  rootH = h;
  tx('h', 'readwrite', function (o) { o.put(h, 'root'); }).catch(function () {});
  runScan({ start: h, basePath: '', init: null, rootName: h.name });
}
async function rescanRoot() {
  if (busy) return;
  var h = await ensureRoot();
  if (!h) { $status.textContent = 'Ana klasöre erişim izni verilmedi.'; return; }
  if (!okOverwrite()) return;
  runScan({ start: h, basePath: '', init: null, rootName: h.name });
}
async function refreshSub() {
  if (busy) return;
  var h = await ensureRoot();
  if (!h) { $status.textContent = 'Ana klasöre erişim izni verilmedi.'; return; }
  var sub;
  try { sub = await window.showDirectoryPicker({ mode: 'read', startIn: h }); }
  catch (e) { if (e.name !== 'AbortError') $status.textContent = 'Klasör seçilemedi; tekrar deneyin.'; return; }
  var rel = await h.resolve(sub);
  if (!rel) { alert('Seçilen klasör, indekslenen ana klasörün içinde olmalı.'); return; }
  if (!rel.length) return runScan({ start: h, basePath: '', init: null, rootName: h.name });
  if (!okOverwrite()) return;
  var prefix = rel.join('/') + '/';
  runScan({ start: sub, basePath: prefix, init: copyExcluding(view, prefix), rootName: h.name });
}

// ---- Liste dosyasından içe aktarma (dir /s /b veya PowerShell çıktısı) ----
function makeDecoder(v) {
  if (!v || !v.length) return new TextDecoder();
  if (v[0] === 0xFF && v[1] === 0xFE) return new TextDecoder('utf-16le');
  if (v[0] === 0xFE && v[1] === 0xFF) return new TextDecoder('utf-16be');
  try { new TextDecoder('utf-8', { fatal: true }).decode(v, { stream: true }); return new TextDecoder('utf-8'); }
  catch (e) { return new TextDecoder('windows-1254'); }
}
async function importList(file) {
  if (busy || !file || !okOverwrite()) return;
  busy = true; ctl = { cancel: false };
  var S = new Store('list'), dirMap = new Map(); S.rootName = file.name;
  var live = view.total === 0; if (live) view = S;
  setUi();
  var timer = setInterval(function () { progress(S, live); if (live && $q.value) render(); }, 500);
  function addLine(line) {
    line = line.trim();
    if (line.charAt(0) === '"' && line.slice(-1) === '"') line = line.slice(1, -1);
    if (line.length < 5 || line.slice(-4).toLowerCase() !== '.pdf') return;
    line = line.replace(/\\/g, '/');
    var s = line.lastIndexOf('/'), dp = line.slice(0, s + 1), di = dirMap.get(dp);
    if (di === undefined) { di = S.addDir(dp); dirMap.set(dp, di); }
    S.add(line.slice(s + 1), di);
  }
  try {
    var reader = file.stream().getReader(), dec = null, rest = '', rounds = 0;
    for (;;) {
      var r = await reader.read();
      if (!dec) dec = makeDecoder(r.value);
      var lines = (rest + (r.done ? dec.decode() : dec.decode(r.value, { stream: true }))).split(/\r?\n/);
      rest = r.done ? '' : lines.pop();
      for (var i = 0; i < lines.length; i++) addLine(lines[i]);
      if (r.done || ctl.cancel) break;
      if (++rounds % 20 === 0) await tick();
    }
  } catch (e) { $status.textContent = 'Liste okunamadı: ' + e.message; }
  clearInterval(timer);
  var cancelled = ctl.cancel; busy = false;
  if (cancelled && !live) { $status.textContent = 'İçe aktarma iptal edildi, eski indeks korunuyor.'; setUi(); return; }
  view = S; setUi(); render();
  var msg = 'Listeden ' + fmt(S.total) + ' PDF alındı';
  $status.textContent = msg + ' — kaydediliyor…';
  try { await persist(S, cancelled); $status.textContent = msg + ' (kaydedildi).'; }
  catch (e) { $status.textContent = msg + ' (kaydedilemedi: ' + e.message + ')'; }
}

// ---- İndeksi dosyaya kaydet / dosyadan yükle (.pdfidx = gzip'li metin) ----
async function exportIdx() {
  if (busy || !view.total) return;
  var handle = null, base = (view.rootName || 'indeks').replace(/[\\/:*?"<>|]/g, '_').replace(/\.[^.]*$/, '');
  if (window.showSaveFilePicker) {
    try {
      handle = await window.showSaveFilePicker({ suggestedName: base + '.pdfidx',
        types: [{ description: 'PDF indeks dosyası', accept: { 'application/octet-stream': ['.pdfidx'] } }] });
    } catch (e) { return; }
  }
  $status.textContent = 'İndeks dosyaya yazılıyor…';
  try {
    var parts = [JSON.stringify({ v: 1, mode: view.mode, rootName: view.rootName, prefix: prefix, total: view.total, dirs: view.dirs }) + '\n'];
    view.chunks.forEach(function (c) {
      var s = new Array(c.names.length);
      for (var i = 0; i < s.length; i++) s[i] = c.dir[i] + '\t' + c.names[i];
      parts.push(s.join('\n') + '\n');
    });
    var gz = new Blob(parts).stream().pipeThrough(new CompressionStream('gzip'));
    if (handle) await gz.pipeTo(await handle.createWritable());
    else {
      var blob = await new Response(gz).blob(), a = document.createElement('a');
      a.href = URL.createObjectURL(blob); a.download = base + '.pdfidx'; a.click();
      setTimeout(function () { URL.revokeObjectURL(a.href); }, 60000);
    }
    $status.textContent = fmt(view.total) + ' PDF içeren indeks dosyaya kaydedildi.';
  } catch (e) { $status.textContent = 'Dışa aktarma hatası: ' + e.message; }
}
async function importIdx(file) {
  if (busy || !file || !okOverwrite()) return;
  busy = true; ctl = { cancel: false };
  var prev = view, S = null, head = null, live = view.total === 0, timer = null;
  setUi();
  try {
    var reader = file.stream().pipeThrough(new DecompressionStream('gzip')).pipeThrough(new TextDecoderStream()).getReader();
    var rest = '', rounds = 0;
    for (;;) {
      var r = await reader.read();
      var lines = (rest + (r.done ? '' : r.value)).split('\n');
      rest = r.done ? '' : lines.pop();
      for (var i = 0; i < lines.length; i++) {
        var line = lines[i];
        if (!head) {
          head = JSON.parse(line);
          if (head.v !== 1) throw new Error('Desteklenmeyen indeks sürümü');
          S = new Store(head.mode); S.rootName = head.rootName; S.dirs = head.dirs;
          if (live) view = S;
          (function (S2) { timer = setInterval(function () { progress(S2, live); if (live && $q.value) render(); }, 500); })(S);
          continue;
        }
        if (!line) continue;
        var t = line.indexOf('\t');
        S.add(line.slice(t + 1), +line.slice(0, t));
      }
      if (r.done || ctl.cancel) break;
      if (++rounds % 20 === 0) await tick();
    }
    if (!S) throw new Error('Geçersiz indeks dosyası');
  } catch (e) {
    clearInterval(timer); busy = false; view = prev; setUi(); render();
    $status.textContent = 'İndeks yüklenemedi: ' + e.message; return;
  }
  clearInterval(timer);
  var cancelled = ctl.cancel; busy = false;
  if (cancelled && !live) { view = prev; setUi(); $status.textContent = 'Yükleme iptal edildi, eski indeks korunuyor.'; return; }
  view = S;
  if (head && head.prefix && !prefix) { prefix = normPrefix(head.prefix); $prefix.value = prefix; tx('h', 'readwrite', function (o) { o.put(prefix, 'prefix'); }).catch(function () {}); }
  if (S.mode === 'fs') { // kayıtlı ana klasör bu indekse uymuyorsa unut; ilk açışta yeniden seçilir
    try {
      var h = await tx('h', 'readonly', function (o) { return o.get('root'); });
      if (h && h.name === S.rootName) rootH = h;
      else { rootH = null; await tx('h', 'readwrite', function (o) { o.delete('root'); }); }
    } catch (e) {}
  }
  setUi(); render();
  var msg = 'İndeks dosyasından ' + fmt(S.total) + ' PDF yüklendi';
  $status.textContent = msg + ' — kaydediliyor…';
  try { await persist(S, cancelled); $status.textContent = msg + ' (tarayıcıya kaydedildi).' + (S.mode === 'fs' && !rootH ? ' Dosya açmak için ilk tıklamada ana klasör (' + S.rootName + ') istenecek.' : ''); }
  catch (e) { $status.textContent = msg + ' (kaydedilemedi: ' + e.message + ')'; }
}

// ---- Büyüyen veritabanı dosyası (.pdfidx v2): sıkıştırılmış bloklar, her oturumda sona eklenir ----
var MAGIC = new TextEncoder().encode('PDFIDX2\n');
var DBTYPES = [{ description: 'PDF veritabanı', accept: { 'application/octet-stream': ['.pdfidx'] } }];
function okOverwrite() { return !dbReady || confirm('Bu işlem veritabanı dosyasını (' + dbH.name + ') baştan yazacak. Devam edilsin mi?'); }
async function writeBlock(w, head, lines) {
  var text = JSON.stringify(head) + '\n' + (lines.length ? lines.join('\n') + '\n' : '');
  var gz = await new Response(new Blob([text]).stream().pipeThrough(new CompressionStream('gzip'))).arrayBuffer();
  var len = new Uint8Array(4); new DataView(len.buffer).setUint32(0, gz.byteLength);
  await w.write(len); await w.write(gz);
}
async function writeFull(h, S) {
  var w = await h.createWritable();
  try {
    await w.write(MAGIC);
    await writeBlock(w, { k: 'h', v: 2, mode: S.mode, rootName: S.rootName, prefix: prefix }, []);
    for (var i = 0; i < S.dirs.length; i += 50000) await writeBlock(w, { k: 'd', dirs: S.dirs.slice(i, i + 50000) }, []);
    for (var ci = 0; ci < S.chunks.length; ci++) {
      var c = S.chunks[ci], lines = new Array(c.names.length);
      for (var j = 0; j < lines.length; j++) lines[j] = c.dir[j] + '\t' + c.names[j];
      await writeBlock(w, { k: 'a' }, lines);
    }
    await w.close();
  } catch (e) { try { await w.abort(); } catch (x) {} throw e; }
}
async function appendDb(h, newDirs, lines) {
  if (!newDirs.length && !lines.length) return;
  var size = (await h.getFile()).size;
  var w = await h.createWritable({ keepExistingData: true });
  try {
    await w.seek(size);
    for (var i = 0; i < newDirs.length; i += 50000) await writeBlock(w, { k: 'd', dirs: newDirs.slice(i, i + 50000) }, []);
    for (var j = 0; j < lines.length; j += 20000) await writeBlock(w, { k: 'a' }, lines.slice(j, j + 20000));
    await w.close();
  } catch (e) { try { await w.abort(); } catch (x) {} throw e; }
}
async function readDb(file) {
  if ((await file.slice(0, 8).text()) !== 'PDFIDX2\n') throw new Error('Bu dosya veritabanı biçiminde değil ("İndeksi dosyadan yükle" ile açın).');
  var S = new Store('fs'), pos = 8, n = 0;
  while (pos + 4 <= file.size) {
    var len = new DataView(await file.slice(pos, pos + 4).arrayBuffer()).getUint32(0);
    if (pos + 4 + len > file.size) break; // yarım kalmış blok yok sayılır
    var text = await new Response(file.slice(pos + 4, pos + 4 + len).stream().pipeThrough(new DecompressionStream('gzip'))).text();
    pos += 4 + len;
    var nl = text.indexOf('\n'), hd = JSON.parse(nl < 0 ? text : text.slice(0, nl));
    if (hd.k === 'h') { S.mode = hd.mode; S.rootName = hd.rootName; S.prefix0 = hd.prefix || ''; }
    else if (hd.k === 'd') { for (var d = 0; d < hd.dirs.length; d++) S.dirs.push(hd.dirs[d]); }
    else if (hd.k === 'a') {
      var lines = text.slice(nl + 1).split('\n');
      for (var i = 0; i < lines.length; i++) {
        var l = lines[i]; if (!l) continue;
        var t = l.indexOf('\t'); S.add(l.slice(t + 1), +l.slice(0, t));
      }
    }
    if (++n % 10 === 0) { $status.textContent = 'Veritabanı okunuyor… ' + fmt(S.total) + ' PDF'; await tick(); }
  }
  return S;
}
async function persist(S, partial) {
  if (dbH && dbReady) await writeFull(dbH, S); else await saveStore(S, partial);
}
async function loadFromDb(h, interactive) {
  var p = await h.queryPermission({ mode: 'readwrite' });
  if (p !== 'granted' && interactive) p = await h.requestPermission({ mode: 'readwrite' });
  if (p !== 'granted') return false;
  busy = true; setUi(); $status.textContent = 'Veritabanı okunuyor…';
  try {
    var S = await readDb(await h.getFile());
    view = S; dbH = h; dbReady = true;
    if (S.prefix0 && !prefix) { prefix = normPrefix(S.prefix0); $prefix.value = prefix; tx('h', 'readwrite', function (o) { o.put(prefix, 'prefix'); }).catch(function () {}); }
    if (S.mode === 'fs') {
      try {
        var r = await tx('h', 'readonly', function (o) { return o.get('root'); });
        if (r && r.name === S.rootName) rootH = r; else rootH = null;
      } catch (e) {}
    }
    $status.textContent = 'Veritabanı yüklendi: ' + h.name + ' — ' + fmt(S.total) + ' PDF.';
  } catch (e) { busy = false; setUi(); $status.textContent = 'Veritabanı okunamadı: ' + e.message; return false; }
  busy = false; setUi(); render(); return true;
}
async function createDb() {
  if (busy) return;
  if (!window.showSaveFilePicker) { alert('Bu özellik Chrome veya Edge gerektirir.'); return; }
  var h; try { h = await window.showSaveFilePicker({ suggestedName: (view.rootName || 'DMS').replace(/\.[^.]*$/, '') + '.pdfidx', types: DBTYPES }); } catch (e) { return; }
  busy = true; setUi(); $status.textContent = 'Veritabanı dosyası yazılıyor…';
  try {
    if (!view.rootName && rootH && view.mode === 'fs') view.rootName = rootH.name;
    await writeFull(h, view);
    dbH = h; dbReady = true;
    tx('h', 'readwrite', function (o) { o.put(h, 'db'); }).catch(function () {});
    $status.textContent = 'Veritabanı dosyası oluşturuldu: ' + h.name + ' (' + fmt(view.total) + ' PDF).' +
      (view.total ? '' : ' Şimdi "Klasör seç ve indeksle" ile ilk taramayı yapın; sonuç bu dosyaya yazılır.');
  } catch (e) { $status.textContent = 'Dosya yazılamadı: ' + e.message; }
  busy = false; setUi();
}
async function openDb() {
  if (busy) return;
  if (!window.showOpenFilePicker) { alert('Bu özellik Chrome veya Edge gerektirir.'); return; }
  var hs; try { hs = await window.showOpenFilePicker({ types: DBTYPES, multiple: false }); } catch (e) { return; }
  if (await loadFromDb(hs[0], true)) tx('h', 'readwrite', function (o) { o.put(hs[0], 'db'); }).catch(function () {});
}
function buildDiff(S) {
  var dirIndex = new Map(), perDir = [];
  S.dirs.forEach(function (p, i) { dirIndex.set(p, i); });
  S.chunks.forEach(function (c, ci) {
    for (var i = 0; i < c.dir.length; i++) { var d = c.dir[i]; (perDir[d] || (perDir[d] = [])).push(ci * 65536 + i); }
  });
  return { dirIndex: dirIndex, perDir: perDir, lines: [] };
}
async function updateDb(useSub) {
  if (busy || !dbReady || view.mode !== 'fs') return;
  var root = await ensureRoot();
  if (!root) { $status.textContent = rootH ? 'Ana klasöre erişim izni verilmedi.' : 'Önce bir sonuca tıklayıp ana klasörü seçin (veya "Klasör seç ve indeksle" kullanın).'; return; }
  var start = root, base = '';
  if (useSub) {
    var sh; try { sh = await window.showDirectoryPicker({ mode: 'read', startIn: root }); } catch (e) { return; }
    var rel = await root.resolve(sh);
    if (!rel) { alert('Seçilen klasör, ana klasörün içinde olmalı.'); return; }
    start = sh; base = rel.length ? rel.join('/') + '/' : '';
  }
  try {
    if ((await dbH.queryPermission({ mode: 'readwrite' })) !== 'granted' && (await dbH.requestPermission({ mode: 'readwrite' })) !== 'granted') {
      $status.textContent = 'Veritabanı dosyasına yazma izni verilmedi.'; return;
    }
  } catch (e) { $status.textContent = 'Veritabanı izni alınamadı: ' + e.message; return; }
  busy = true; ctl = { cancel: false }; setUi();
  var S = view, d0 = S.dirs.length, diff = buildDiff(S);
  var timer = setInterval(function () {
    $status.textContent = 'Yeni dosyalar aranıyor… ' + fmt(diff.lines.length) + ' yeni PDF bulundu (toplam ' + fmt(S.total) + ').';
    if ($q.value) render();
  }, 500);
  try { await scan(start, base, S, ctl, diff); } catch (e) { $status.textContent = 'Tarama hatası: ' + e.message; }
  clearInterval(timer);
  var cancelled = ctl.cancel, added = diff.lines.length;
  try {
    await appendDb(dbH, S.dirs.slice(d0), diff.lines);
    $status.textContent = (cancelled ? 'Durduruldu: ' : '') + fmt(added) + ' yeni PDF veritabanı dosyasına eklendi (toplam ' + fmt(S.total) + ').';
  } catch (e) {
    $status.textContent = 'Dosyaya yazılamadı: ' + e.message + ' — eklenenler yalnızca bellekte; veritabanını yeniden açıp tekrar deneyin.';
  }
  busy = false; setUi(); render();
}

// ---- Arama ----
function highlight(text, terms) {
  var n = norm(text);
  if (n.length !== text.length) return esc(text);
  var mark = new Array(text.length).fill(false);
  terms.forEach(function (t) {
    var p = n.indexOf(t);
    while (p !== -1) { for (var k = p; k < p + t.length; k++) mark[k] = true; p = n.indexOf(t, p + 1); }
  });
  var html = '', open = false;
  for (var i = 0; i < text.length; i++) {
    if (mark[i] && !open) { html += '<mark>'; open = true; }
    if (!mark[i] && open) { html += '</mark>'; open = false; }
    html += esc(text[i]);
  }
  return html + (open ? '</mark>' : '');
}
function render() {
  var terms = norm($q.value).split(/\s+/).filter(Boolean);
  first = null;
  if (!terms.length) {
    $list.innerHTML = '';
    $info.textContent = view.total ? fmt(view.total) + ' PDF indeksli — aramak için yazın.' : '';
    return;
  }
  var out = [], count = 0, T = terms.length, t0 = terms[0];
  for (var ci = 0; ci < view.chunks.length; ci++) {
    var keys = view.chunks[ci].keys;
    for (var i = 0; i < keys.length; i++) {
      var k = keys[i];
      if (k.indexOf(t0) < 0) continue;
      var ok = true;
      for (var j = 1; j < T; j++) if (k.indexOf(terms[j]) < 0) { ok = false; break; }
      if (!ok) continue;
      count++;
      if (out.length < MAX * 2) out.push(ci, i);
    }
  }
  if (!out.length) { $list.innerHTML = '<li class="empty">Eşleşme bulunamadı.</li>'; $info.textContent = ''; return; }
  first = [out[0], out[1]];
  var html = '';
  for (var m = 0; m < out.length; m += 2) {
    var c = view.chunks[out[m]], idx = out[m + 1];
    var p = view.dirs[c.dir[idx]];
    html += '<li data-c="' + out[m] + '" data-i="' + idx + '"><div class="name">' + highlight(c.names[idx], terms) +
            '</div><div class="path">' + esc(disp(p)) +
            '</div><button class="copy" title="Yolu kopyala">Kopyala</button></li>';
  }
  $list.innerHTML = html;
  $info.textContent = count > MAX ? fmt(count) + ' eşleşme — ilk ' + MAX + ' gösteriliyor, aramayı daraltın.' : fmt(count) + ' eşleşme.';
}

// ---- Dosya açma / yol kopyalama ----
function normPrefix(s) {
  s = s.trim().replace(/^"|"$/g, '').replace(/\//g, '\\');
  return s && s.slice(-1) !== '\\' ? s + '\\' : s;
}
// Tam (ağ) yol: yol zaten mutlaksa olduğu gibi, değilse "Ağ yolu öneki" ile birleştirilir
function fullPath(p) {
  var s = p.replace(/\//g, '\\');
  if (/^(\\\\|[A-Za-z]:\\)/.test(s)) return s;
  return prefix ? prefix + s : null;
}
function disp(p) { return fullPath(p) || (view.mode === 'fs' ? view.rootName + '/' + p : p); }
function fileUrl(p) {
  p = p.replace(/\\/g, '/');
  var unc = p.indexOf('//') === 0;
  var segs = p.split('/').map(function (s, i) { return (i === 0 && /^[A-Za-z]:$/.test(s)) ? s : encodeURIComponent(s); });
  return unc ? 'file:' + segs.join('/') : 'file:///' + segs.join('/');
}
async function openEntry(ci, i) {
  var c = view.chunks[ci], name = c.names[i], path = view.dirs[c.dir[i]];
  if (view.mode === 'list') {
    var lp = fullPath(path + name);
    if (!lp) { alert('Klasör yolu eksik. Üstteki "Ağ yolu öneki" alanına tam yolu yazın, örn. \\\\sunucu\\paylasim\\DMS\\'); $prefix.focus(); return; }
    window.open(fileUrl(lp), '_blank'); return;
  }
  var d = await ensureRoot();
  if (!d) {
    if (!rootH) {
      $status.textContent = 'Bu indeks için ana klasörü seçin: ' + view.rootName;
      var nh; try { nh = await window.showDirectoryPicker({ mode: 'read' }); } catch (e) { return; }
      rootH = nh;
      tx('h', 'readwrite', function (o) { o.put(nh, 'root'); }).catch(function () {});
      $status.textContent = 'Ana klasör bağlandı (' + nh.name + '). Dosyayı açmak için sonuca tekrar tıklayın.';
    } else alert('Ana klasöre erişim izni verilmedi.');
    return;
  }
  var w = window.open('', '_blank');
  try {
    var parts = path.split('/').filter(Boolean);
    for (var k = 0; k < parts.length; k++) d = await d.getDirectoryHandle(parts[k]);
    var f = await (await d.getFileHandle(name)).getFile();
    var url = URL.createObjectURL(new Blob([f], { type: 'application/pdf' }));
    if (w) w.location.href = url; else window.open(url, '_blank');
    setTimeout(function () { URL.revokeObjectURL(url); }, 600000);
  } catch (err) {
    if (w) w.close();
    var fp = fullPath(path + name);
    if (fp) { window.open(fileUrl(fp), '_blank'); return; }
    alert('Dosya açılamadı (taşınmış, silinmiş veya izin verilmemiş olabilir):\n' + path + name + '\n' + err.message);
  }
}
function copyPath(ci, i) {
  var c = view.chunks[ci], p = view.dirs[c.dir[i]] + c.names[i];
  var text = disp(p);
  if (navigator.clipboard) navigator.clipboard.writeText(text).catch(function () { prompt('Yol:', text); });
  else prompt('Yol:', text);
}

// ---- Olaylar ----
var timer;
$q.addEventListener('input', function () { clearTimeout(timer); timer = setTimeout(render, 120); });
$q.addEventListener('keydown', function (e) { if (e.key === 'Enter' && first) openEntry(first[0], first[1]); });
$list.addEventListener('click', function (e) {
  var li = e.target.closest('li[data-c]');
  if (!li) return;
  var ci = +li.dataset.c, i = +li.dataset.i;
  if (e.target.closest('.copy')) copyPath(ci, i); else openEntry(ci, i);
});
$pick.addEventListener('click', pickFull);
$rescan.addEventListener('click', rescanRoot);
$sub.addEventListener('click', refreshSub);
$stop.addEventListener('click', function () { if (ctl) ctl.cancel = true; });
$listbtn.addEventListener('click', function () { $listfile.click(); });
$prefix.addEventListener('change', function () {
  prefix = normPrefix($prefix.value); $prefix.value = prefix;
  tx('h', 'readwrite', function (o) { o.put(prefix, 'prefix'); }).catch(function () {});
  render();
});
$dbcreate.addEventListener('click', createDb);
$dbopen.addEventListener('click', openDb);
$dbload.addEventListener('click', function () { if (dbH) loadFromDb(dbH, true); });
$dbadd.addEventListener('click', function () { updateDb(false); });
$dbaddsub.addEventListener('click', function () { updateDb(true); });
$exportbtn.addEventListener('click', exportIdx);
$importbtn.addEventListener('click', function () { $idxfile.click(); });
$idxfile.addEventListener('change', function () { var f = $idxfile.files[0]; $idxfile.value = ''; importIdx(f); });
$listfile.addEventListener('change', function () { var f = $listfile.files[0]; $listfile.value = ''; importList(f); });

// ---- Açılışta kayıtlı indeksi yükle ----
(async function () {
  try { prefix = (await tx('h', 'readonly', function (o) { return o.get('prefix'); })) || ''; $prefix.value = prefix; } catch (e) {}
  try {
    var dh = await tx('h', 'readonly', function (o) { return o.get('db'); });
    if (dh) { dbH = dh; if (!(await loadFromDb(dh, false))) $status.textContent = 'Veritabanı dosyası bağlı: ' + dh.name + ' — yüklemek için "Kayıtlı veritabanını yükle" düğmesine basın.'; }
  } catch (e) {}
  if (!dbH) try {
    var S = await loadStore();
    if (S) {
      view = S;
      $status.textContent = 'Kayıtlı indeks yüklendi: ' + fmt(S.total) + ' PDF (' + new Date(S.meta.at).toLocaleString('tr-TR') +
        (S.meta.partial ? ', yarım kalmış tarama' : '') + ').';
    }
  } catch (e) {}
  setUi(); render(); $q.focus();
})();
})();
