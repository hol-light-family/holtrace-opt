(() => {
  const sheet = document.getElementById('dark-theme');
  const system = window.matchMedia(sheet.media);
  const key = 'holtrace-theme';
  let choice;
  let toggle;

  function isDark() {
    return choice === 'dark' || (choice !== 'light' && system.matches);
  }

  function update() {
    sheet.media = choice === 'dark' ? 'all' : choice === 'light' ? 'not all' : system.media;
    toggle?.setAttribute('aria-pressed', String(isDark()));
  }

  function loadChoice() {
    try {
      choice = window.localStorage.getItem(key);
    } catch {
      // Storage can be disabled. The current page still accepts a choice.
    }
    update();
  }

  loadChoice();
  system.addEventListener('change', update);
  window.addEventListener('pageshow', loadChoice);
  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) loadChoice();
  });

  document.addEventListener('DOMContentLoaded', () => {
    toggle = document.getElementById('theme-toggle');
    toggle.addEventListener('click', () => {
      choice = isDark() ? 'light' : 'dark';
      update();
      try {
        window.localStorage.setItem(key, choice);
      } catch {
        // The change applies for the lifetime of this page.
      }
    });
    update();
    toggle.hidden = false;
  });
})();
