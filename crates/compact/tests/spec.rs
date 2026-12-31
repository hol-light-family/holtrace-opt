//! The specification exists twice: `holtrace-c.md` next to the code, and
//! `docs/holtrace-c.html` in the manual. Both have to say the same.

/// The text between the tags of `html`.
fn without_tags(html: &str) -> String {
    let mut text = String::new();
    for part in html.split('<') {
        // tags inside a word, as in `<code>x</code>s`, leave no gap
        let (tag, rest) = part.split_once('>').unwrap_or(("", part));
        let name = tag.trim_start_matches('/').split(' ').next().unwrap();
        if !["", "a", "code", "em", "strong"].contains(&name) {
            text.push(' ');
        }
        text.push_str(rest);
    }
    text.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&amp;", "&")
}

/// The text of `md` without Markdown's markup. Code stays exactly as it is.
fn without_markup(md: &str) -> String {
    let mut fenced = false;
    let mut text = String::new();
    for line in md.lines() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
        } else if fenced {
            text.push_str(line);
        } else {
            let item = line.trim_start().split_once(". ").filter(|(n, _)| n.parse::<u32>().is_ok());
            let line = item.map_or(line, |(_, rest)| rest).trim_start_matches(['#', '-', ' ']);
            // a line between the head and the body of a table
            let line = if line.chars().all(|c| "|- ".contains(c)) { "" } else { line };
            for (k, part) in line.split('`').enumerate() {
                text.push_str(&if k % 2 == 1 { part.into() } else { without_targets(part).replace(['*', '['], "").replace('|', " ") });
            }
        }
        text.push('\n');
    }
    text
}

/// The text of `md` without the targets of its links.
fn without_targets(md: &str) -> String {
    let mut parts = md.split("](");
    let mut text = parts.next().unwrap().to_string();
    for part in parts {
        text.push_str(part.split_once(')').unwrap().1);
    }
    text
}

#[test]
fn both_copies_of_the_specification_say_the_same() {
    let md = include_str!("../holtrace-c.md");
    let html = include_str!("../../../docs/holtrace-c.html");
    let main = html.split_once("<main>").unwrap().1.split_once("</main>").unwrap().0;
    let (md, html) = (without_markup(md), without_tags(main));
    let (md, html): (Vec<_>, Vec<_>) = (md.split_whitespace().collect(), html.split_whitespace().collect());
    if let Some(i) = (0..md.len().max(html.len())).find(|&i| md.get(i) != html.get(i)) {
        let near = |w: &[&str]| w[i.saturating_sub(8).min(w.len())..(i + 8).min(w.len())].join(" ");
        panic!("holtrace-c.md:   {}\nholtrace-c.html: {}", near(&md), near(&html));
    }
}
