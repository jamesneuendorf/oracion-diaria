const CACHE_NAME = 'od-hl-28ab4dca';
const SAMPLE_CACHE = 'lsb-piano-samples-v1';
const SHELL_URLS = [
  './',
  './index.html',
  './oracion-diaria.css',
  './oracion-diaria.js',
  './manifest.webmanifest',
  './icon.svg',
  './data/daily-calendar.json',
  './data/church-year-lectionary.json',
  './data/psalms-index.json'
];
self.addEventListener('install', (ev) => {
  ev.waitUntil(caches.open(CACHE_NAME).then((c) => c.addAll(SHELL_URLS)).then(() => self.skipWaiting()));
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
      ev.respondWith(caches.open(CACHE_NAME).then((c) => c.match(req).then((hit) => {
        const net = fetch(req).then((r) => { if (r && r.ok) c.put(req, r.clone()); return r; }).catch(() => hit);
        return hit || net;
      })));
      return;
    }
    /* Network-first for HTML/CSS/JS shell so GitHub Pages updates appear immediately on mobile */
    ev.respondWith(fetch(req).then((r) => {
      if (r && r.ok) { const cl = r.clone(); caches.open(CACHE_NAME).then((c) => c.put(req, cl)); }
      return r;
    }).catch(() => caches.match(req)));
    return;
  }
  if ((url.hostname === 'tambien.github.io' || url.hostname === 'tonejs.github.io') && url.pathname.endsWith('.mp3')) {
    ev.respondWith(caches.open(SAMPLE_CACHE).then((c) => c.match(req).then((hit) => hit || fetch(req).then((r) => {
      if (r && r.ok) c.put(req, r.clone());
      return r;
    }))));
    return;
  }
  if (url.hostname.includes('biblia.com') || url.hostname.includes('bolls.life')) {
    ev.respondWith(fetch(req).then((r) => {
      if (r && r.ok) { const cl = r.clone(); caches.open(CACHE_NAME).then((c) => c.put(req, cl)); }
      return r;
    }).catch(() => caches.match(req)));
  }
});
