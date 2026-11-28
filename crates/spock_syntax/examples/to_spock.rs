//! Prints a TLA+ module as `.spock`: `cargo gc run -p spock_syntax --example to_spock -- M.tla`.

fn main() {
    let path = std::env::args().nth(1).expect("usage: to_spock <file.tla>");
    let source = std::fs::read_to_string(&path).expect("a readable file");
    let module = spock_syntax::parse_module(&source).expect("a TLA+ module");
    print!("{}", spock_syntax::print_spock(&[module]));
}
