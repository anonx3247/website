// Draws the GitHub contribution graph (last year) as an SVG in GitHub's colours.
(function () {
  var box = document.getElementById('gh');
  if (!box) return;
  fetch('https://github-contributions-api.jogruber.de/v4/anonx3247?y=last')
    .then(function (r) { return r.json(); })
    .then(function (d) {
      var days = d.contributions, s = 9, g = 3, step = s + g;
      // Keep the most recent whole weeks, an even number of them, so the two halves match.
      var last = new Date(days[days.length - 1].date).getDay();
      var weeks = Math.floor((days.length - (last + 1)) / 7) + 1;
      if (weeks % 2) weeks -= 1;
      days = days.slice(days.length - ((weeks - 1) * 7 + last + 1));
      var half = weeks / 2;
      var svg = '<svg viewBox="0 0 ' + (half * step - g) + ' ' + (14 * step - g) + '" role="img" aria-label="' + d.total.lastYear + ' contributions in the last year">';
      days.forEach(function (day, i) {
        var w = Math.floor(i / 7), row = w < half ? 0 : 1;
        svg += '<rect class="l' + day.level + '" x="' + ((w - row * half) * step) + '" y="' + ((i % 7) * step + row * 7 * step) + '" width="' + s + '" height="' + s + '" rx="2"><title>' + day.count + ' on ' + day.date + '</title></rect>';
      });
      box.innerHTML = svg + '</svg>';
      var c = document.getElementById('gh-total');
      if (c) c.textContent = d.total.lastYear.toLocaleString('en') + ' contributions in the last year';
    })
    .catch(function () { box.innerHTML = '<a href="https://github.com/anonx3247">github.com/anonx3247</a>'; });
})();
