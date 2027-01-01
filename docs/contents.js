(() => {
  const sections = Array.from(document.querySelectorAll('.contents a[href^="#"]'))
    .map(link => ({ link, heading: document.getElementById(link.hash.slice(1)) }))
    .filter(({ heading }) => heading);
  let active;
  let scheduled = false;

  function update() {
    scheduled = false;
    const readingLine = Math.min(120, window.innerHeight * .22);
    const root = document.scrollingElement;
    const atEnd = root.scrollTop > 0 && root.scrollHeight - root.scrollTop - root.clientHeight <= 2;
    let section;
    for (const entry of sections) {
      if (!atEnd && entry.heading.getBoundingClientRect().top > readingLine) break;
      section = entry;
    }
    if (section === active) return;
    active?.link.removeAttribute('aria-current');
    section?.link.setAttribute('aria-current', 'location');
    active = section;
  }

  function scheduleUpdate() {
    if (scheduled) return;
    scheduled = true;
    window.requestAnimationFrame(update);
  }

  window.addEventListener('scroll', scheduleUpdate, { passive: true });
  window.addEventListener('resize', scheduleUpdate);
  window.addEventListener('hashchange', scheduleUpdate);
  window.addEventListener('pageshow', scheduleUpdate);
  scheduleUpdate();
})();
