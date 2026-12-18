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
