// The HTML is also the no-script edition. Each piece links to its own story.
const board = document.getElementById("stacks");
const map = board.querySelector(".drawing");
const web = map.querySelector(".web");
const reader = document.getElementById("reader");
const clearButton = document.getElementById("clear");
const connections = document.getElementById("connections");
const defaultLinks = [...connections.children];
const edges = JSON.parse(document.getElementById("bridges").textContent);
const pieces = [...map.querySelectorAll(".piece")];
const legend = [...board.querySelectorAll(".method")];
const byKey = new Map(pieces.map(p => [p.dataset.key, p]));
const methods = p => p.dataset.methods.split(" ").filter(Boolean);
const lane = p => p.closest(".tower").dataset.stack;
const label = p => p.querySelector("span:last-child").innerText.replaceAll("\n", " ");
const source = p => byKey.get(p.dataset.target) || p;
const control = key => byKey.get(key) || legend.find(el => el.dataset.method === key);
let pinned = null;
let selection = null;
let routes = [];
board.classList.add("interactive");
document.getElementById("instructions").textContent = matchMedia("(pointer: coarse)").matches
  ? "Swipe to explore · Tap to pin" : "Hover to trace · Click to pin · Esc to clear";
reader.querySelector(".introduction").classList.add("current");

// Use the page's own SVG namespace. End the curves at the edges of the
// rectangles, with a small dot at each end and a halo over the paper grid.
function svg(tag, attributes) {
  const el = document.createElementNS(web.namespaceURI, tag);
  for (const [name, value] of Object.entries(attributes)) el.setAttribute(name, value);
  web.append(el);
}
function draw() {
  web.replaceChildren();
  const origin = map.getBoundingClientRect();
  for (const [a, b, kind] of [...routes].reverse()) {
    const s = a.getBoundingClientRect();
    const t = b.getBoundingClientRect();
    const same = lane(a) === lane(b);
    const right = !same && s.left < t.left;
    const x = (right ? s.right : s.left) - origin.left;
    const y = s.top + s.height / 2 - origin.top;
    const u = (right || same ? t.left : t.right) - origin.left;
    const v = t.top + t.height / 2 - origin.top;
    // Borrow the empty sky for long links. Rise along the edges of the
    // columns, leaving the text in the intervening towers unobstructed.
    const start = a.closest(".tower").getBoundingClientRect();
    const end = b.closest(".tower").getBoundingClientRect();
    const l = (right ? start.right : start.left) - origin.left;
    const r = (right || same ? end.left : end.right) - origin.left;
    const turn = right ? 14 : -14;
    const sky = origin.height * (kind === "thread" ? .112 : .087);
    const mid = (y + v) / 2;
    const d = Math.abs(l-r) < 1
      ? `M${x} ${y} C${l+turn*.7} ${y-10} ${l} ${mid-10} ${l} ${mid} S${l-turn*.5} ${v-8} ${u} ${v}`
      : `M${x} ${y} Q${l} ${y} ${l} ${y-12} V${sky+15} Q${l} ${sky} ${l+turn} ${sky}
         Q${(l+r)/2} ${sky+12} ${r-turn} ${sky} Q${r} ${sky} ${r} ${sky+15}
         V${v-12} Q${r} ${v} ${u} ${v}`;
    svg("path", {d, class: "halo"});
    svg("path", {d, class: kind});
    for (const [cx, cy] of [[x, y], [u, v]]) svg("circle", {cx, cy, r: 3.4});
  }
}
function chip(p, kind, explanation) {
  const link = document.createElement("a");
  link.dataset.jump = p.dataset.key;
  link.href = "#story-" + p.dataset.key;
  link.className = "jump " + kind;
  link.title = label(p) + " · " + explanation;
  const destination = ["Trial", "Adapted", "Used"].includes(kind) ? p.dataset.key.split("-")[0] : lane(p);
  link.textContent = kind + " · " + destination;
  link.setAttribute("aria-label", link.textContent + " · " + label(p));
  connections.append(link);
}
function trace(item, family) {
  const origin = item && source(item);
  const tags = item ? methods(item) : [family];
  const related = new Set();
  const parallels = new Map();
  const direct = new Map();
  if (item) {
    related.add(item);
    related.add(origin);
  }
  for (const p of pieces) {
    if (!methods(p).some(tag => tags.includes(tag))) continue;
    related.add(p);
    if (!p.matches(".brick") || (item && lane(item) === lane(p))) continue;
    // Use a single representative per lane for the dotted color links.
    // This keeps the labels readable even for very widely shared methods.
    const previous = parallels.get(lane(p));
    if (!previous || p.offsetHeight > previous.offsetHeight) parallels.set(lane(p), p);
  }
  for (const el of legend) el.classList.toggle("matched", tags.includes(el.dataset.method));
  if (origin) {
    for (const e of edges) {
      if (e.a !== origin.dataset.key && e.b !== origin.dataset.key) continue;
      const peer = byKey.get(e.a === origin.dataset.key ? e.b : e.a);
      related.add(peer);
      parallels.delete(lane(peer));
      if (!direct.has(peer)) direct.set(peer, []);
      direct.get(peer).push(e);
    }
  }
  for (const p of pieces) p.classList.toggle("matched", related.has(p));
  for (const [p, receipts] of direct) {
    const kind = receipts[0].kind;
    routes.push([item, p, kind]);
    chip(p, {USED: "Used", PORT: "Adapted", TRY: "Trial"}[kind],
         receipts.map(e => e.route + " · " + e.detail).join("\n"));
  }
  let from = item;
  for (const p of parallels.values()) {
    if (from) routes.push([from, p, "thread"]);
    if (!item) from = p;
    chip(p, "Similar", "Shared method only");
  }
  if (item?.dataset.target) chip(origin, "Fits", "See the result this would extend");
  if (!tags.length) chip(item.closest(".tower").querySelector(".brick"), "Start", "See this lane’s foundation");
  document.getElementById("connection-title").textContent = (pinned ? "Pinned · " : "") +
    (item ? lane(item) + " connections" : "Across the stacks");
  draw();
}
function show(key) {
  selection = key;
  const el = control(key);
  for (const p of [...pieces, ...legend]) {
    p.classList.remove("matched");
    p.classList.toggle("chosen", p === el);
    p.classList.toggle("pinned", p === el && !!pinned);
    if (p === el && pinned) p.setAttribute("aria-current", "true");
    else p.removeAttribute("aria-current");
  }
  reader.querySelector(".current").classList.remove("current");
  const note = el ? document.getElementById("story-" + key) : reader.querySelector(".introduction");
  note.classList.add("current");
  reader.classList.toggle("active", !!el);
  reader.classList.remove("above");
  reader.scrollTop = 0;
  map.classList.toggle("tracing", !!el);
  clearButton.hidden = !el;
  connections.replaceChildren();
  routes = [];
  if (el) {
    trace(byKey.get(key), key);
    if (byKey.has(key) && el.getBoundingClientRect().bottom > reader.getBoundingClientRect().top) {
      reader.classList.add("above");
    }
  } else {
    web.replaceChildren();
    document.getElementById("connection-title").textContent = "Follow an idea";
    connections.append(...defaultLinks);
  }
}
function pin(key, jump = false) {
  pinned = jump || key !== pinned ? key : null;
  show(pinned);
  if (jump) {
    const el = control(key);
    el.focus({preventScroll: true});
    el.scrollIntoView({block: "center", inline: "center"});
    reader.classList.remove("above");
  }
}
for (const el of [...pieces, ...legend]) {
  const key = el.dataset.key || el.dataset.method;
  el.addEventListener("pointerenter", event => {
    if (!pinned && event.pointerType !== "touch") show(key);
  });
  el.addEventListener("focus", () => {
    if (!pinned) show(key);
  });
  el.addEventListener("click", event => {
    event.preventDefault();
    pin(key);
  });
}
board.addEventListener("pointerleave", () => {
  if (!pinned && selection) show(null);
});
board.addEventListener("focusout", event => {
  if (!pinned && !board.contains(event.relatedTarget)) show(null);
});
board.addEventListener("click", event => {
  const link = event.target.closest("[data-jump]");
  if (link) {
    event.preventDefault();
    pin(link.dataset.jump, true);
  } else if (event.target === clearButton || !event.target.closest("a, .reader")) {
    pin(null);
  }
});
document.addEventListener("keydown", event => {
  if (event.key === "Escape" && selection) pin(null);
});
new ResizeObserver(draw).observe(map);
window.addEventListener("scroll", () => {
  if (reader.classList.contains("above") && map.getBoundingClientRect().bottom < innerHeight * .55) {
    reader.classList.remove("above");
  }
}, {passive: true});

// Without scripts the archive, every lane of stops, and every report remain native details.
const inspector = document.getElementById("inspect");
const select = inspector.querySelector("select");
const reports = inspector.querySelectorAll("details");
function choose(seam) {
  select.value = seam;
  for (const report of reports) {
    report.hidden = report.id !== "s" + seam;
    report.open = !report.hidden;
  }
}
choose(select.value);
select.addEventListener("change", () => choose(select.value));
select.hidden = false;

const filters = document.querySelector(".filters");
const lanes = document.querySelectorAll("#walls details");
function filter(lane) {
  for (const button of filters.querySelectorAll("button")) {
    button.setAttribute("aria-pressed", String(button.dataset.lane === lane));
  }
  for (const group of lanes) {
    group.hidden = lane !== "all" && group.id !== "walls-" + lane;
    group.open = !group.hidden;
  }
}
filters.addEventListener("click", event => {
  if (event.target.dataset.lane) filter(event.target.dataset.lane);
});
filters.hidden = false;

function follow() {
  const target = document.getElementById(location.hash.slice(1));
  if (!target) return;
  if (target.id.startsWith("story-")) {
    pin(target.id.slice(6), true);
    return;
  }
  const drawer = target.closest("#technical-ledger");
  if (drawer) {
    if (selection) pin(null);
    drawer.open = true;
  }
  if (target.matches("details")) target.open = true;
  if (target.matches("#inspect details")) {
    choose(target.id.slice(1));
    inspector.scrollIntoView();
  } else if (target.matches("#walls details")) {
    filter(target.id.slice(6));
    document.getElementById("walls").scrollIntoView();
  } else {
    target.scrollIntoView();
  }
}
window.addEventListener("hashchange", follow);
document.addEventListener("click", event => {
  if (event.target.hash && event.target.hash === location.hash) {
    event.preventDefault();
    follow();
  }
});
follow();
