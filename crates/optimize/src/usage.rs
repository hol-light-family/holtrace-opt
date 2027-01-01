//! The commands and their options: which exist, which belong together, and
//! the help texts.

/// A command. The first one has no name: it is what the program does without.
pub struct Command {
    pub name: &'static str,
    /// its arguments
    pub arguments: &'static str,
    pub about: &'static str,
    /// Names in [`OPTIONS`]. Any other option is an error.
    pub options: &'static [&'static str],
}

/// An option, with the name of its value or nothing.
pub struct Opt {
    pub name: &'static str,
    pub value: &'static str,
    pub about: &'static str,
}

pub const COMMANDS: &[Command] = &[
    Command {
        name: "",
        arguments: "INPUT.50 -o OUTPUT.50 [OPTION..] [NAME..]",
        about: "\
Writes a shorter proof of the theorems NAME.. (default: all named
theorems) of the trace INPUT.50.",
        options: &[
            "--output",
            "--preset",
            "--config",
            "--passes",
            "--disable",
            "--minimise",
            "--seconds",
            "--memory-mb",
            "--threads",
            "--claims",
            "--no-claims",
            "--no-check",
            "--verify",
            "--stats",
            "--quiet",
            "--print-config",
        ],
    },
    Command {
        name: "prune",
        arguments: "INPUT.50 -o OUTPUT.50 [OPTION..] [NAME..]",
        about: "\
Only drops the lines that the theorems do not need. Fast, and needs
little memory.",
        options: &["--output", "--claims", "--no-claims", "--no-check", "--verify", "--quiet"],
    },
    Command {
        name: "validate",
        arguments: "TRACE [NAME..]",
        about: "\
Checks every inference and claim of TRACE with a kernel that is proved
correct, and prints the axioms, the definitions and the theorems NAME..
(default: all named theorems). TRACE can be in HOLTrace-c. The exit status
is 0 if the trace is valid, 1 if an inference is refused, and 2 if there is
no answer, for example because the file is missing or a HOLTrace-c file is
damaged.",
        options: &["--quiet"],
    },
    Command {
        name: "compare",
        arguments: "OLD NEW [--alpha] [NAME..]",
        about: "\
Checks with the same kernel that the trace NEW proves the same theorems as
the trace OLD, without further axioms. By default, the selected sequents
must have the same bound-variable names. The exit status is 0 if the
comparison succeeds, 1 if it finds a difference, and 2 for no answer.",
        options: &["--alpha", "--quiet"],
    },
    Command {
        name: "merge",
        arguments: "INPUT.50.. -o OUTPUT.50 [OPTION..]",
        about: "\
Puts the theorems of all inputs into one trace and proves each fact
once. Fails if the theorems of two inputs mention something that they
define in different ways or orders. For more sharing, shrink the output
with --preset joint.",
        options: &["--output", "--claims", "--no-claims", "--no-check", "--verify", "--quiet"],
    },
    Command {
        name: "split",
        arguments: "INPUT.50.. -o DIRECTORY [OPTION..]",
        about: "\
Writes common parts of the inputs once: base.50, family-1.50, .. for
similar inputs, and INPUT.delta with the rest of each. A line of the file
parts.mk names the files of each input. These, one after the other, are a
trace that proves the theorems of INPUT. Shrink the inputs first. With
--preset joint, also shrinks all together. The options for passes and
limits need --preset, --config or --passes.",
        options: &[
            "--output",
            "--read-weight",
            "--no-families",
            "--base",
            "--any-order",
            "--preset",
            "--config",
            "--passes",
            "--disable",
            "--minimise",
            "--seconds",
            "--memory-mb",
            "--threads",
            "--claims",
            "--no-claims",
            "--no-check",
            "--verify",
            "--quiet",
            "--print-config",
        ],
    },
    Command {
        name: "compact",
        arguments: "INPUT.50 -o OUTPUT.5c [OPTION..] [NAME..]",
        about: "\
Writes all axioms, definitions and named theorems in HOLTrace-c. Giving
theorem names selects just those theorems and their dependencies. Another
version of this program may not read the file. For the smallest file,
shorten INPUT.50 with --preset compact first.",
        options: &["--output", "--no-check", "--verify", "--quiet"],
    },
    Command {
        name: "expand",
        arguments: "INPUT.5c -o OUTPUT.50 [OPTION..]",
        about: "\
Replays a trace in the experimental format HOLTrace-c and writes the
primitive inferences as an ordinary trace, preserving the declarations
and all named theorems. Use --no-claims for implicit theorem results.",
        options: &["--output", "--claims", "--no-claims", "--no-check", "--quiet"],
    },
];

pub const OPTIONS: &[Opt] = &[
    Opt { name: "--output", value: "FILE", about: "the file or directory to write; also -o" },
    Opt { name: "--read-weight", value: "W", about: "cost of a byte that a check of one input reads,\nif a stored byte costs 1 (default: 0.03)" },
    Opt { name: "--no-families", value: "", about: "only a base and deltas" },
    Opt {
        name: "--base",
        value: "FILE.50",
        about: "writes only deltas, for files that are there; for\na base and a family, use it twice. Not together\nwith options for passes, limits or common files",
    },
    Opt { name: "--any-order", value: "", about: "with --base: a delta may say the definitions of\nits input in another order" },
    Opt {
        name: "--preset",
        value: "NAME",
        about: "fast, default, max, inferences (the shortest proof,\nwhatever its size), joint (for `split`, or for the\noutput of `merge`), compact (before `compact`), or\nlarge (in slices, for very long proofs in mathematics)",
    },
    Opt { name: "--config", value: "FILE", about: "a configuration file; start from --print-config" },
    Opt { name: "--passes", value: "A,B,C", about: "just these passes, in this order" },
    Opt { name: "--disable", value: "PASS", about: "leave out a pass (can be repeated)" },
    Opt { name: "--minimise", value: "WHAT", about: "inferences, bytes or replay" },
    Opt { name: "--seconds", value: "N", about: "write the best result so far after this time" },
    Opt { name: "--memory-mb", value: "N", about: "the same if the program uses more memory between\ntwo passes. It leaves out passes that could need more.\nOnly on Linux" },
    Opt { name: "--threads", value: "N", about: "threads to use, by default one for each processor,\nat most 8. Without a limit, the output stays the same" },
    Opt {
        name: "--claims",
        value: "",
        about: "state every theorem after its inference, as for\n`holtrace-verify`. By default, the output has claims\nif an input has them, and always after `expand`.\nWith --base, it has them if the base does",
    },
    Opt { name: "--no-claims", value: "", about: "write smaller files, which do not state the theorems" },
    Opt {
        name: "--no-check",
        value: "",
        about: "do not read the output again. By default, every\ninference in it is run once more, and what it says\nis compared with the input. After `prune`,
nothing is compared.\nWithout this check, commands that rewrite a proof\nstill run its inferences once before they write it",
    },
    Opt { name: "--alpha", value: "", about: "allow renaming bound variables in the selected\nhypotheses and conclusions" },
    Opt { name: "--verify", value: "", about: "compare the input and output with the verified checker\nbefore publishing the output. Shortening allows\nrenaming bound variables. For a selected compact\nproof, compare the pruned input with the original trace" },
    Opt { name: "--stats", value: "FILE", about: "a report as JSON" },
    Opt { name: "--quiet", value: "", about: "no progress on standard error" },
    Opt { name: "--print-config", value: "", about: "show the configuration in effect and stop" },
    // these belong to every command
    Opt { name: "--list-passes", value: "", about: "show all passes and their options and stop" },
    Opt { name: "--version", value: "", about: "show the version and stop; also -V" },
    Opt { name: "--help", value: "", about: "show this text, or that of a command, and stop;\nalso -h" },
];

const EVERYWHERE: &[&str] = &["--list-passes", "--version", "--help"];

impl Command {
    pub fn find(name: &str) -> Option<&'static Command> {
        COMMANDS.iter().find(|c| !c.name.is_empty() && c.name == name)
    }
    pub fn has(&self, option: &str) -> bool {
        self.options.contains(&option) || EVERYWHERE.contains(&option)
    }
    /// The line that shows the arguments.
    pub fn line(&self) -> String {
        let blank = if self.name.is_empty() { "" } else { " " };
        format!("holtrace-opt {}{blank}{}", self.name, self.arguments)
    }
    fn summary(&self) -> String {
        format!("{}\n{}", self.line(), indent(self.about, 4))
    }
    /// The help text. The one without a name also shows all others.
    pub fn help(&self) -> String {
        let mut s = if self.name.is_empty() {
            let all: String = COMMANDS.iter().map(Command::summary).collect();
            format!("{all}\n`holtrace-opt COMMAND --help` shows the options of a command.\nWithout a command:\n")
        } else {
            format!("{}\n", self.summary())
        };
        for o in OPTIONS.iter().filter(|o| self.has(o.name)) {
            let left = format!("{} {}", o.name, o.value);
            s += &format!("    {left:20} {}\n", indent(o.about, 25).trim());
        }
        s
    }
}

fn indent(text: &str, by: usize) -> String {
    text.lines().map(|l| format!("{:by$}{l}\n", "")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_option_is_described_and_used() {
        for c in COMMANDS {
            for o in c.options {
                assert!(OPTIONS.iter().any(|x| x.name == *o), "{o} of {:?} has no description", c.name);
            }
            assert!(c.help().lines().all(|l| l.chars().count() <= 80), "{:?}", c.name);
        }
        for o in OPTIONS {
            assert!(COMMANDS.iter().any(|c| c.has(o.name)), "{}", o.name);
        }
    }
}
