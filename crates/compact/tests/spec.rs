//! Checks the format reference `holtrace-c.md`: the examples prove what the
//! text says, and `docs/holtrace-c.html` in the manual is the same page.
//!
//! After a change of the Markdown file, write the HTML file with
//!
//! ```sh
//! UPDATE_DOCS=1 cargo test -p compact --test spec
//! ```
#![cfg(feature = "convert")]

use compact::replay::inspect_proof;

const SPEC: &str = include_str!("../holtrace-c.md");

/// The lines of code block `n`, without the explanations on the right.
fn block(n: usize) -> String {
    let text = SPEC.split("```").nth(2 * n + 1).unwrap().strip_prefix("text\n").unwrap();
    text.lines().map(|l| l.split("  ").next().unwrap().to_owned() + "\n").collect()
}

/// A sequent without types and brackets, which the page and the program write
/// in different ways.
fn plain(sequent: &str) -> String {
    let text = sequent.replace(":bool", "").replace(['(', ')', '[', ']'], "").replace("|-", "⊢");
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What `file` proves under the name `X`.
fn proved(file: &str) -> String {
    let r = inspect_proof(file.as_bytes()).unwrap_or_else(|e| panic!("{e}\n{file}"));
    let th = r.named.iter().find(|n| n.1 == "X").unwrap().0;
    plain(&r.proof.show_thm(th, 1000))
}

#[test]
fn the_examples_prove_what_the_page_says() {
    let first = block(0);
    assert_eq!(first.len(), 130);
    assert_eq!(proved(&first.replace("Truth", "X")), "⊢ T");
    // the declarations for the examples are the block after the one with a structure
    let context = first + &block(2);
    // "`=LINE` proves `SEQUENT`"; all these lines declare theorem 2
    let words = SPEC.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut count = 0;
    for (before, after) in words.match_indices("` proves `").map(|(i, m)| (&words[..i], &words[i + m.len()..])) {
        let line = before.rsplit('`').next().unwrap();
        if line.starts_with('=') {
            assert_eq!(proved(&format!("{context}{line}\n/2 X\n")), plain(after.split('`').next().unwrap()), "{line}");
            count += 1;
        }
    }
    assert!(count >= 20, "{count} examples");
}

/// The tables of the introduction, with an expression and its term or theorem
/// in each row, for the state of the sample file before its line `=`.
#[test]
fn the_introduction_reads_expressions_correctly() {
    let sample = block(0);
    let (terms, _) = sample.split_once(':').unwrap();
    let (theorems, _) = sample.split_once("\n=q").unwrap();
    let mut count = 0;
    for row in SPEC.lines().filter(|l| l.starts_with("| `") && l.contains("` | `")) {
        let cells: Vec<_> = row.split(" | ").map(|c| c.trim_matches(['|', ' ', '`'])).collect();
        let [expression, result, _] = cells[..] else {
            continue;
        };
        let (file, expected) = if result.starts_with('⊢') {
            (format!("{theorems}\n={expression}\n/1 X\n"), result.to_owned())
        } else if expression.starts_with(['%', '\\', '@']) && !result.starts_with("(=)") {
            (format!("{terms}=r{expression}\n/0 X\n"), format!("⊢ {result} = {result}"))
        } else {
            continue;
        };
        assert_eq!(proved(&file), plain(&expected), "{row}");
        count += 1;
    }
    assert!(count >= 10, "{count} rows");
}

// ---- the page in the manual ----

fn escape(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;")
}

/// Code, links, `**strong**` and `*emphasis*`.
fn inline(text: &str) -> String {
    let split = |start: &str, end: &str| {
        let (before, rest) = text.split_once(start)?;
        let (inside, after) = rest.split_once(end)?;
        Some((before, inside, after))
    };
    // code first: it can contain the other marks
    if let Some((before, code, after)) = split("`", "`") {
        // a link or emphasis around code
        let open = before.rfind('[').filter(|&i| !before[i..].contains("]("));
        if let Some((i, (label, rest))) = open.and_then(|i| Some((i, text[i + 1..].split_once("](")?))) {
            let (target, rest) = rest.split_once(')').unwrap();
            return format!("{}<a href=\"{}\">{}</a>{}", inline(&text[..i]), link(target), inline(label), inline(rest));
        }
        if before.matches("**").count() % 2 == 1 {
            let (before, rest) = text.split_once("**").unwrap();
            let (inside, after) = rest.split_once("**").unwrap();
            return format!("{}<strong>{}</strong>{}", inline(before), inline(inside), inline(after));
        }
        let class = if code.contains('⊢') { " class=\"sequent\"" } else { "" };
        return format!("{}<code{class}>{}</code>{}", inline(before), escape(code), inline(after));
    }
    if let Some((before, rest)) = text.split_once('[').filter(|p| p.1.contains("](")) {
        let (label, rest) = rest.split_once("](").unwrap();
        let (target, after) = rest.split_once(')').unwrap();
        return format!("{}<a href=\"{}\">{}</a>{}", inline(before), link(target), inline(label), inline(after));
    }
    for (mark, tag) in [("**", "strong"), ("*", "em")] {
        if let Some((before, inside, after)) = split(mark, mark) {
            return format!("{}<{tag}>{}</{tag}>{}", inline(before), inline(inside), inline(after));
        }
    }
    escape(text)
}

/// The page is in another directory than the Markdown file.
fn link(target: &str) -> &str {
    target.strip_prefix("https://hol-light-family.github.io/holtrace-opt/").unwrap_or(target)
}

/// The anchor that GitHub gives a heading.
fn anchor(heading: &str) -> String {
    let text = heading.to_lowercase().replace(' ', "-");
    text.chars().filter(|&c| c.is_alphanumeric() || c == '-' || c == '_').collect()
}

/// The number of characters before the text of a list item, and the kind of list.
fn item(line: &str) -> Option<(usize, &'static str)> {
    if line.starts_with("- ") {
        return Some((2, "ul"));
    }
    let (number, _) = line.split_once(". ")?;
    number.parse::<u32>().ok().map(|_| (number.len() + 2, "ol"))
}

fn row(line: &str, tag: &str) -> String {
    let cells = line.trim_matches('|').split('|');
    let cells: String = cells.map(|c| format!("<{tag}>{}</{tag}>", inline(c.trim()))).collect();
    format!("<tr>{cells}</tr>\n")
}

/// The extra spaces in a listing separate the trace from its annotations.
fn listing(lines: &[&str]) -> String {
    lines
        .iter()
        .map(|line| match line.trim_start().split_once("  ") {
            Some((_, note)) if !note.trim().is_empty() => {
                let note = note.trim_start();
                let prefix = &line[..line.len() - note.len()];
                format!("{}<span class=\"annotation\">{}</span>", escape(prefix), escape(note))
            }
            _ => escape(line),
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn paragraph(text: &str) -> String {
    let class = if text.starts_with("**NOTE:**") { " class=\"notice\"" } else { "" };
    let body = inline(text);
    let body = match body.split_once(": ") {
        Some((prefix, rest))
            if prefix.starts_with("<code>") && (prefix.ends_with("</code>") || prefix.ends_with("</em>")) && !prefix.contains('\n') =>
        {
            format!("<span class=\"signature\">{prefix}</span>: {rest}")
        }
        _ => body,
    };
    format!("<p{class}>{body}</p>\n")
}

fn html(lines: &[&str]) -> String {
    let mut out = String::new();
    let mut i = 0;
    while i < lines.len() {
        let start = i;
        let line = lines[i];
        i += 1;
        if line.is_empty() {
        } else if line.starts_with("```") {
            i += lines[i..].iter().position(|l| *l == "```").unwrap() + 1;
            out += &format!("<pre><code>{}</code></pre>\n", listing(&lines[start + 1..i - 1]));
        } else if let Some(name) = line.strip_prefix("<a name=\"").and_then(|tail| tail.strip_suffix("\"></a>")) {
            assert!(!name.is_empty() && anchor(name) == name);
            out += &format!("<a id=\"{name}\"></a>\n");
        } else if line.starts_with('#') {
            let (level, text) = line.split_once(' ').unwrap();
            let level = level.len();
            let id = if level == 1 { String::new() } else { format!(" id=\"{}\"", anchor(text)) };
            out += &format!("<h{level}{id}>{}</h{level}>\n", inline(text));
        } else if line.starts_with('|') {
            i += lines[i..].iter().take_while(|l| l.starts_with('|')).count();
            let body: String = lines[start + 2..i].iter().map(|l| row(l, "td")).collect();
            out += &format!("<div class=\"scroll\"><table>\n{}{body}</table></div>\n", row(line, "th"));
        } else if let Some((_, list)) = item(line) {
            out += &format!("<{list}>\n");
            i = start;
            while let Some((indent, _)) = lines.get(i).and_then(|l| item(l)) {
                let mut part = vec![&lines[i][indent..]];
                i += 1;
                while i < lines.len()
                    && (lines[i].starts_with(&" ".repeat(indent))
                        || lines[i].is_empty() && lines.get(i + 1).is_some_and(|l| l.starts_with("  ")))
                {
                    part.push(lines[i].get(indent..).unwrap_or(""));
                    i += 1;
                }
                let text = html(&part);
                // an item of one paragraph needs no tag for it
                let one = text.matches("<p>").count() == 1 && text.ends_with("</p>\n");
                let text = if one { text.replace("<p>", "").replace("</p>\n", "") } else { text.trim_end().to_owned() };
                out += &format!("<li>{text}</li>\n");
            }
            out += &format!("</{list}>\n");
        } else {
            let more = |l: &&&str| !l.is_empty() && !l.starts_with("```") && item(l).is_none();
            i += lines[i..].iter().take_while(more).count();
            out += &paragraph(&lines[start..i].join("\n"));
        }
    }
    out
}

#[test]
fn the_page_in_the_manual_is_the_same() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/holtrace-c.html");
    let old = std::fs::read_to_string(path).unwrap();
    let (head, rest) = old.split_once("<div class=\"editorial-layout\">\n").unwrap();
    let foot = rest.split_once("</main>").unwrap().1;
    let lines: Vec<_> = SPEC.lines().collect();
    let contents: String = lines
        .iter()
        .filter_map(|line| line.strip_prefix("## "))
        .map(|title| format!("<li><a href=\"#{}\">{}</a></li>\n", anchor(title), inline(title)))
        .collect();
    let new = format!(
        "{head}<div class=\"editorial-layout\">\n\
         <nav class=\"contents\" aria-label=\"On this page\">\n\
         <p class=\"contents-title\">On this page</p>\n\
         <ul>\n{contents}</ul>\n</nav>\n\
         <main id=\"content\" tabindex=\"-1\">\n{}</main>{foot}",
        html(&lines),
    );
    if std::env::var_os("UPDATE_DOCS").is_some() {
        std::fs::write(path, new).unwrap();
    } else {
        assert!(old == new, "docs/holtrace-c.html is out of date; run UPDATE_DOCS=1 cargo test -p compact --test spec");
    }
}
