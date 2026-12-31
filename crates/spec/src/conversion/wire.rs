//! Proof that reading a written HOLTrace-c file gives the same commands. The writer
//! is in `compact/write.rs` and the reader in `compact/wire.rs`.
use crate::{compact, spelling, v1};
use crate::compact::{wire as grammar, write};
use crate::compact::wire::{Command, File, Symbol, Symbols};
use crate::v1::write as ordinary;
use vstd::prelude::*;
use vstd::string::*;

verus! {

proof fn scan(b: Seq<u8>, i: int, n: nat)
    requires n < 0x1_0000_0000nat, 0 <= i, i + spelling::base32(n).len() <= b.len(),
        b.subrange(i, i + spelling::base32(n).len()) == spelling::base32(n)
    ensures grammar::digits(b,i,0) == grammar::digits(b,i+spelling::base32(n).len(),n),
        spelling::base32(n).len() > 0, v1::digit(b[i]) >= 0
    decreases n
{
    let d = n % 32;
    let c = if d < 10 { (48+d) as u8 } else { (55+d) as u8 };
    if n < 32 {
        ordinary::part(b,i,spelling::base32(n),0);
        assert(b[i] == c);
    } else {
        let k = i + spelling::base32(n/32).len();
        assert(b.subrange(i,k) =~= spelling::base32(n/32));
        scan(b,i,n/32);
        ordinary::part(b,i,spelling::base32(n),spelling::base32(n/32).len() as int);
        assert(b[k] == c);
        assert(32*(n/32)+d == n);
    }
}

proof fn number(b: Seq<u8>, i: int, n: nat, rest: Seq<u8>, blank: bool)
    requires n < 0x1_0000_0000nat, 0 <= i <= b.len(), b.skip(i) == spelling::base32(n) + rest,
        rest.len() == 0 || v1::digit(rest[0]) < 0
    ensures grammar::number(b,i,blank) == (v1::Field {
        value:n, end:i+spelling::base32(n).len()+if blank && rest.len()>0 && rest[0]==b' ' { 1int } else { 0int }
    })
{
    ordinary::split(b,i,spelling::base32(n),rest);
    scan(b,i,n);
    let j = i + spelling::base32(n).len();
    if rest.len()>0 { assert(b[j] == rest[0]); }
}

proof fn field(b: Seq<u8>, i: int, n: nat, rest: Seq<u8>)
    requires n < 0x1_0000_0000nat, 0 <= i <= b.len(), b.skip(i) == spelling::field(n)+rest
    ensures i+spelling::field(n).len()<=b.len(), grammar::number(b,i,true) == (v1::Field { value:n, end:i+spelling::field(n).len() }),
        b.skip(i+spelling::field(n).len()) == rest
{
    assert(spelling::field(n) =~= spelling::base32(n) + seq![b' ']);
    assert(b.skip(i) =~= spelling::base32(n)+(seq![b' ']+rest));
    number(b,i,n,seq![b' ']+rest,true);
    ordinary::split(b,i,spelling::field(n),rest);
}

proof fn arguments(b: Seq<u8>, i: int, xs: Seq<nat>, tail: Seq<u8>)
    requires 0 <= i <= b.len(), b.skip(i)==spelling::numbers(xs)+tail, ordinary::bounded(xs,0x1_0000_0000nat)
    ensures grammar::arguments(b,i,xs.len()) == Some((xs,i+spelling::numbers(xs).len())),
        spelling::printable_name(spelling::numbers(xs)), b.skip(i+spelling::numbers(xs).len())==tail
    decreases xs.len()
{
    if xs.len() == 0 { assert(xs =~= seq![]); return; }
    let n=xs[0]; let rest=xs.drop_first();
    assert forall|j:int| 0<=j<rest.len() implies #[trigger] rest[j]<0x1_0000_0000nat by { assert(rest[j]==xs[j+1]); }
    assert(b.skip(i) =~= spelling::field(n)+(spelling::numbers(rest)+tail));
    field(b,i,n,spelling::numbers(rest)+tail);
    arguments(b,i+spelling::field(n).len(),rest,tail);
    ordinary::printable_number(n);
    ordinary::printable_join(spelling::field(n),spelling::numbers(rest));
    assert(seq![n]+rest =~= xs);
}

proof fn names(ns: Seq<Seq<u8>>)
    requires forall|i:int| 0<=i<ns.len() ==> spelling::printable_name(#[trigger] ns[i])
    ensures spelling::printable_name(spelling::delimited(ns))
    decreases ns.len()
{
    if ns.len()>0 {
        let rest=ns.drop_first();
        assert(rest =~= ns.skip(1));
        assert forall|i:int| 0<=i<rest.len() implies spelling::printable_name(#[trigger] rest[i]) by {assert(rest[i]==ns[i+1]);}
        names(rest);
        assert(ns[0].push(b']') =~= ns[0]+seq![b']']);
        ordinary::printable_join(ns[0],seq![b']']);
        ordinary::printable_join(ns[0].push(b']'),spelling::delimited(rest));
    }
}

proof fn symbol_alphabet(op:u8)
    requires grammar::numbered(op) || grammar::unnumbered(op)
    ensures v1::digit(op)<0, 32<=op<=126
{}

proof fn tokens(b: Seq<u8>, i: int, xs: Symbols)
    requires write::writable_tokens(xs), 0<=i<=b.len(), b.skip(i)==write::tokens(xs)
    ensures grammar::symbols(b,i)==Some(xs), spelling::printable_name(write::tokens(xs))
    decreases xs.len()
{
    if xs.len()==0 { assert(xs =~= seq![]); assert(b.skip(i).len()==b.len()-i); return; }
    let x=xs[0]; let rest=xs.drop_first(); let tail=write::tokens(rest);
    symbol_alphabet(x.op);
    assert forall|j:int| 0<=j<rest.len() implies ({
        let y=#[trigger] rest[j]; (grammar::unnumbered(y.op) && y.number==0 || grammar::numbered(y.op) && y.number<0x1_0000_0000nat)
        && (y.op!=b'Y' || y.number<0x4000_0000nat)
    }) by { assert(rest[j]==xs[j+1]); }
    let ds=if grammar::numbered(x.op) { spelling::base32(x.number) } else { seq![] };
    assert(b.skip(i) =~= seq![x.op]+(ds+tail));
    ordinary::split(b,i,seq![x.op],ds+tail);
    ordinary::part(b,i,seq![x.op],0);
    assert(b[i]==x.op);
    if rest.len()>0 {
        symbol_alphabet(rest[0].op); assert(tail[0]==rest[0].op);
    } else { assert(tail =~= Seq::<u8>::empty());
    }
    if grammar::numbered(x.op) { number(b,i+1,x.number,tail,false); ordinary::printable_number(x.number); }
    let j=i+1+ds.len();
    ordinary::split(b,i+1,ds,tail);
    assert(grammar::token(b,i)==Some((x,j)));
    ordinary::split(b,i+1,ds,tail);
    tokens(b,j,rest);
    ordinary::printable_join(seq![x.op],ds);
    ordinary::printable_join(seq![x.op]+ds,tail);
    assert(seq![x]+rest =~= xs);
}

proof fn read_tyvar(c: Command)
    requires write::writable(c), matches!(c, Command::TyVar(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::TyVar(n) => {
            assert(b.skip(1) =~= n); ordinary::printable_join(seq![b'a'],n); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_named(c: Command)
    requires write::writable(c), matches!(c, Command::Const(..) | Command::Var(..) | Command::Def(..) | Command::Name(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::Const(n,i) | Command::Var(n,i) | Command::Def(n,i) | Command::Name(n,i) => {
            let op=b[0];
            assert(b.skip(1) =~= spelling::field(i)+n);
            field(b,1,i,n);
            ordinary::printable_number(i);
            ordinary::printable_join(seq![op],spelling::field(i));
            ordinary::printable_join(seq![op]+spelling::field(i),n);
            assert(b =~= (seq![op]+spelling::field(i))+n); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_index(c: Command)
    requires write::writable(c), matches!(c, Command::Axiom(..) | Command::TyDef2(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::Axiom(i) | Command::TyDef2(i) => {
            assert(b.skip(1) =~= spelling::base32(i));
            number(b,1,i,seq![],true); ordinary::printable_number(i);
            ordinary::printable_join(seq![b[0]],spelling::base32(i));
            assert(b =~= seq![b[0]]+spelling::base32(i)); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_type_app(c: Command)
    requires write::writable(c), matches!(c, Command::TyApp(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::TyApp(n,ys) => {
            let tail=spelling::numbers(ys)+n;
            assert(b.skip(1) =~= spelling::field(ys.len())+tail);
            field(b,1,ys.len(),tail);
            arguments(b,1int+spelling::field(ys.len()).len(),ys,n);
            ordinary::printable_number(ys.len());
            ordinary::printable_join(seq![b'b'],spelling::field(ys.len()));
            ordinary::printable_join(spelling::numbers(ys),n);
            ordinary::printable_join(seq![b'b']+spelling::field(ys.len()),tail);
            assert(b =~= (seq![b'b']+spelling::field(ys.len()))+tail); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_type_def(c: Command)
    requires write::writable(c), matches!(c, Command::TyDef(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::TyDef(a,t,h,ns) => {
            let words=spelling::delimited(ns);
            let tail=seq![b']']+words;
            assert(b.skip(1) =~= spelling::field(a)+(spelling::field(t)+(spelling::field(h)+tail)));
            field(b,1,a,spelling::field(t)+(spelling::field(h)+tail));
            let i=1int+spelling::field(a).len();
            field(b,i,t,spelling::field(h)+tail);
            let j=i+spelling::field(t).len();
            field(b,j,h,tail);
            let k=j+spelling::field(h).len();
            ordinary::split(b,k,seq![b']'],words);
            assert(b[k]==b']');
            names(ns);
            ordinary::read_names(b,k+1,ns,seq![]);
            assert(seq![]+ns =~= ns);
            ordinary::printable_number(a); ordinary::printable_number(t); ordinary::printable_number(h);
            ordinary::printable_join(seq![b']'],words);
            ordinary::printable_join(spelling::field(h),tail);
            ordinary::printable_join(spelling::field(t),spelling::field(h)+tail);
            ordinary::printable_join(spelling::field(a),spelling::field(t)+spelling::field(h)+tail);
            let u=spelling::field(a)+(spelling::field(t)+(spelling::field(h)+tail));
            ordinary::printable_join(seq![b'A'],u);
            assert(b =~= seq![b'A']+u); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_expression(c: Command)
    requires write::writable(c), matches!(c, Command::Proof(..) | Command::Term(..) | Command::Macro(..) | Command::Digits(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::Proof(xs) | Command::Term(xs) | Command::Macro(xs) | Command::Digits(xs) => {
            assert(b.skip(1) =~= write::tokens(xs)); tokens(b,1,xs);
            ordinary::printable_join(seq![b[0]],write::tokens(xs));
            assert(b =~= seq![b[0]]+write::tokens(xs)); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

proof fn read_mp(c: Command)
    requires write::writable(c), matches!(c, Command::Mp(..))
    ensures grammar::command_body(write::body(c))==Some(c), spelling::printable_name(write::body(c))
{
    let b=write::body(c);
    match c {
        Command::Mp(i) => {
            let x=Symbol {op:b'#',number:i}; let xs=seq![x];
            assert forall|k:int| 0<=k<xs.len() implies #[trigger] xs[k]==x by {};
            assert(write::writable_tokens(xs));
            assert(xs[0]==x); assert(xs.drop_first() =~= Seq::<Symbol>::empty());
            reveal_with_fuel(write::tokens,2);
            assert(b.skip(1) =~= write::tokens(xs)); tokens(b,1,xs);
            ordinary::printable_join(seq![b'M'],write::tokens(xs));
            assert(b =~= seq![b'M']+write::tokens(xs)); assert(spelling::printable_name(b));
            reveal(grammar::command_body);
        },
        _ => {},
    }
}

pub proof fn command_round_trip(c: Command)
    requires write::writable(c)
    ensures grammar::command(write::body(c).push(10)) == Some(c)
{
    let b=write::body(c);
    match c {
        Command::TyVar(..) => read_tyvar(c),
        Command::Const(..) | Command::Var(..) | Command::Def(..) | Command::Name(..) => read_named(c),
        Command::Axiom(..) | Command::TyDef2(..) => read_index(c),
        Command::TyApp(..) => read_type_app(c),
        Command::TyDef(..) => read_type_def(c),
        Command::Proof(..) | Command::Term(..) | Command::Macro(..) | Command::Digits(..) => read_expression(c),
        Command::Mp(..) => read_mp(c),
    }
    assert(b.push(10).drop_last() =~= b);
    assert forall|i:int| 0<=i<b.len() implies 32<=#[trigger] b.push(10)[i]<=126 by { assert(b.push(10)[i]==b[i]); }
}

pub proof fn file_round_trip(f: File)
    requires write::writable_file(f)
    ensures grammar::decode(write::lines(f))==Some(f), grammar::parses(write::lines(f).flatten(),f)
    decreases f.commands.len()
{
    let rs=write::lines(f);
    if f.commands.len()==0 {
        let h=grammar::HEADER.spec_bytes();
        reveal_strlit("HOLTrace-c ");
        is_ascii_spec_bytes(grammar::HEADER);
        assert(is_ascii(grammar::HEADER));
        assert forall|i:int| 0<=i<h.len() implies 32<=#[trigger] h[i]<=126 by { assert(h[i]==grammar::HEADER@[i] as u8); }
        let b=h+spelling::base32(f.recent);
        assert(b.skip(h.len() as int) =~= spelling::base32(f.recent));
        assert(b.take(h.len() as int) =~= h);
        number(b,h.len() as int,f.recent,seq![],false);
        ordinary::printable_number(f.recent); ordinary::printable_join(h,spelling::base32(f.recent));
        assert(rs[0].drop_last() =~= b);
        assert forall|i:int| 0<=i<rs[0].len()-1 implies 32<=#[trigger] rs[0][i]<=126 by { assert(rs[0][i]==b[i]); }
        assert(f.commands =~= seq![]);
    } else {
        let p=File{commands:f.commands.drop_last(),..f};
        assert forall|i:int| 0<=i<p.commands.len() implies write::writable(#[trigger] p.commands[i]) by { assert(p.commands[i]==f.commands[i]); }
        file_round_trip(p);
        assert(rs.drop_last() =~= write::lines(p)) by {
            assert forall|i:int| 0<=i<rs.len()-1 implies #[trigger] rs.drop_last()[i]==write::lines(p)[i] by {
                if i>0 { assert(p.commands[i-1]==f.commands[i-1]); }
            }
        }
        let c=f.commands.last(); command_round_trip(c);
        assert(rs.last()==write::body(c).push(10));
        assert(p.commands.push(c) =~= f.commands);
    }
}

}
