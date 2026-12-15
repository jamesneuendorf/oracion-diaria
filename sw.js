const CACHE_NAME = 'od-hl-5f953c93';
const SAMPLE_CACHE = 'lsb-piano-samples-v1';
const SHELL_URLS = [
  './',
  './index.html',
  './oracion-diaria.css',
  './oracion-diaria.css?v=5f953c93',
  './oracion-diaria.js',
  './oracion-diaria.js?v=5f953c93',
  './manifest.webmanifest',
  './apple-touch-icon.png',
  './icon.svg',
  './data/daily-calendar.json',
  './data/church-year-lectionary.json',
  './data/psalms-index.json'
];
function putSafe(cacheName, req, res) {
  if (!res || !res.ok || res.type === 'opaque') return Promise.resolve();
  let cl;
  try { cl = res.clone(); } catch (_) { return Promise.resolve(); }
  return caches.open(cacheName).then((c) => c.put(req, cl)).catch(() => {});
}
function offlineResponse(msg) {
  return new Response(msg || 'Offline', { status: 503, statusText: 'Service Unavailable', headers: { 'Content-Type': 'text/plain; charset=utf-8' } });
}
self.addEventListener('install', (ev) => {
  ev.waitUntil(
    caches.open(CACHE_NAME)
      .then((c) => Promise.all(SHELL_URLS.map((u) => c.add(u).catch(() => null))))
      .then(() => self.skipWaiting())
  );
});
self.addEventListener('activate', (ev) => {
  ev.waitUntil(caches.keys().then((keys) => Promise.all(keys.filter((k) => k !== CACHE_NAME && k !== SAMPLE_CACHE).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', (ev) => {
  const req = ev.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin === self.location.origin) {
    if (url.pathname.includes('/data/')) {
      ev.respondWith(caches.open(CACHE_NAME).then((c) => c.match(req, { ignoreSearch: true }).then((hit) => {
        const net = fetch(req).then((r) => {
          if (r && r.ok && r.type !== 'opaque') ev.waitUntil(putSafe(CACHE_NAME, req, r));
          return r;
        }).catch(() => hit || offlineResponse('Data unavailable offline'));
        if (hit) {
          ev.waitUntil(net);
          return hit;
        }
        return net;
      })));
      return;
    }
    /* Network-first for HTML/CSS/JS shell so GitHub Pages updates appear immediately on mobile */
    ev.respondWith(fetch(req).then((r) => {
      ev.waitUntil(putSafe(CACHE_NAME, req, r));
      return r;
    }).catch(() => caches.match(req, { ignoreSearch: true }).then((hit) => hit || offlineResponse('App offline'))));
    return;
  }
  if ((url.hostname === 'tambien.github.io' || url.hostname === 'tonejs.github.io') && url.pathname.endsWith('.mp3')) {
    ev.respondWith(caches.open(SAMPLE_CACHE).then((c) => c.match(req).then((hit) => hit || fetch(req).then((r) => {
      ev.waitUntil(putSafe(SAMPLE_CACHE, req, r));
      return r;
    }).catch(() => offlineResponse('Audio sample unavailable')))));
    return;
  }
  if (url.hostname.includes('biblia.com') || url.hostname.includes('bolls.life')) {
    ev.respondWith(fetch(req).then((r) => {
      ev.waitUntil(putSafe(CACHE_NAME, req, r));
      return r;
    }).catch(() => caches.match(req).then((hit) => hit || new Response('{"error":"offline"}', { status: 503, headers: { 'Content-Type': 'application/json' } }))));
  }
});
