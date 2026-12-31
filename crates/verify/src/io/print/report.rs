use super::{Valid,Show,notation,numbers,render,types::{Labels,RustLabels}};
use crate::kernel::{arena::*,replay::*,rules::*};
use holtrace_spec::{presentation::{self,report::*,term::*,text::NameText},trace::{state::*,syntax::*}};
use vstd::prelude::*;
use crate::spec::report::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct IoError(std::io::Error);

pub(super) trait Output {
    type Start;
    type Target;
    #[verifier::prophetic]
    spec fn target(&self)->Self::Target;
    spec fn valid(&self)->bool;
    spec fn origin(&self)->Self::Start;
    spec fn text(&self)->Seq<char>;
    fn put(&mut self,s:&str)->(r:std::io::Result<()>)
        requires old(self).valid(),
        ensures r is Ok ==> final(self).valid() && final(self).origin()==old(self).origin() && final(self).target()==old(self).target() && final(self).text()==old(self).text()+s@;
}

#[verifier::external_trait_specification]
trait WriteSpec {type ExternalTraitSpecificationFor: std::io::Write;}



pub(super) proof fn finish<W:std::io::Write>(stream:&Stream<W>)
    requires stream.wf()
    ensures written(stream.initial@,stream.current(),stream.text())
{
    reveal(written);
    let ev=stream.events@;
    assert(exists|events:Seq<(Seq<char>,W)>| stream.text()==events.map_values(|e:(Seq<char>,W)|e.0).flatten()
        && *stream.out==(if events.len()==0 {stream.initial@}else{events.last().1})
        && valid_events(stream.initial@,events)) by {assert(valid_events(stream.initial@,ev));}
}

#[verifier::external_body]
fn write_all<W:std::io::Write>(out:&mut W,bytes:&[u8])->(r:std::io::Result<()>)
    ensures r is Ok ==> write_all_ok(*old(out),bytes@,*final(out))
{out.write_all(bytes)}

pub(super) struct Stream<'a,W:std::io::Write> {
    pub(super) out:&'a mut W,
    pub(super) events:Ghost<Seq<(Seq<char>,W)>>,
    pub(super) initial:Ghost<W>,
}

impl<W:std::io::Write> Stream<'_,W> {
    pub(super) open spec fn current(&self)->W{*self.out}
    pub(super) open spec fn wf(&self)->bool {
        valid_events(self.initial@,self.events@) && *self.out==(if self.events@.len()==0{self.initial@}else{self.events@.last().1})
    }
}

impl<W:std::io::Write> Output for Stream<'_,W> {
    open spec fn valid(&self)->bool {self.wf()}
    type Start=W;
    type Target=W;
    #[verifier::prophetic]
    open spec fn target(&self)->W {*final(self.out)}
    open spec fn origin(&self)->W {self.initial@}
    open spec fn text(&self)->Seq<char> {self.events@.map_values(|e:(Seq<char>,W)|e.0).flatten()}
    fn put(&mut self,s:&str)->std::io::Result<()> {
        write_all(self.out,s.as_bytes())?;
        proof {
            let old_events=self.events@;
            self.events=Ghost(old_events.push((s@,*self.out)));
            let parts=old_events.map_values(|e:(Seq<char>,W)|e.0);
            assert(self.events@.map_values(|e:(Seq<char>,W)|e.0) =~= parts.push(s@));
            parts.lemma_flatten_push(s@);
            assert(self.events@.drop_last() =~= old_events);
            assert(valid_events(self.initial@,self.events@));
        }
        Ok(())
    }
}


pub(super) open spec fn label_text()->NameText {
    |n:Name|holtrace_spec::presentation::text::ascii_label(n)
}

fn label(a:&Arena,id:u32)->(s:String)
    requires a.wire@,a.wf(),id<a.nv@.len()
    ensures s@==label_text()(a.nv@[id as int])
{
    proof {reveal(Arena::wf_names);}
    let bytes=&a.names[id as usize];let mut s=String::new();
    let mut plain=bytes.len()>0;
    for i in 0..bytes.len()
        invariant
            plain==(bytes.len()>0 && forall|j:int|0<=j<i ==>
                holtrace_spec::presentation::text::standard(#[trigger] bytes@[j]) || bytes@[j]==b'.' || bytes@[j]==b'-'),
    {
        let c=bytes[i];
        if !(super::types::ordinary(c)||c==b'.'||c==b'-') {plain=false;}
    }
    super::types::ascii(bytes.as_slice(),plain,&mut s);
    assert(s@ =~= holtrace_spec::presentation::text::ascii_label(bytes@));
    s
}

pub(super) open spec fn term_label()->NameText{RustLabels(Ghost(true)).term_text()}
pub(super) open spec fn ty_label()->NameText{RustLabels(Ghost(true)).type_text()}

pub(super) proof fn wire_labels()
    ensures term_label()==(|n:Name|ascii_term_name(n)),
        ty_label()==(|n:Name|holtrace_spec::presentation::text::ascii_type_name(n)),
        label_text()==(|n:Name|holtrace_spec::presentation::text::ascii_label(n))
{
    assert(term_label() =~= (|n:Name|ascii_term_name(n)));
    assert(ty_label() =~= (|n:Name|holtrace_spec::presentation::text::ascii_type_name(n)));
}

fn put_theorem(sh:&Show,x:&XThm,out:&mut String)
    requires sh.a.wire@,sh.knows(sh.state@),x.ok(sh.a)
    ensures final(out)@==old(out)@+theorem(sh.state@,x.v(sh.a),term_label(),ty_label())
{
    let ghost t=x.v(sh.a);
    for i in 0..x.hyps.len()
        invariant sh.a.wire@,sh.knows(sh.state@),x.ok(sh.a),t==x.v(sh.a),
            out@==old(out)@+hypotheses(sh.state@,t.hyps.take(i as int),term_label(),ty_label())
    {
        let h=x.hyps[i];
        proof { assert(h<sh.a.mv@.len());assert(t.hyps[i as int]==sh.a.mv@[h as int]);
            assert(t.hyps.take(i+1int).drop_last() =~= t.hyps.take(i as int)); }
        if i>0 {out.push_str(", ");}
        out.push_str(&render::statement_text(sh,h));
    }
    assert(t.hyps.take(x.hyps.len() as int) =~= t.hyps);
    if x.hyps.is_empty(){out.push_str("|- ");}else{out.push_str(" |- ");}
    out.push_str(&render::statement_text(sh,x.c));
}

fn put_count(s:&mut String,n:usize,what:&str)
    ensures final(s)@==old(s)@+count(n as nat,what@)
{
    numbers::put(n as u128,s);s.push(' ');s.push_str(what);
    if n!=1{s.push('s');}
    assert(s@ =~= old(s)@+count(n as nat,what@));
}

proof fn prefix<A>(xs:Seq<A>,f:spec_fn(A)->Seq<char>,i:int)
    requires 0<=i<xs.len()
    ensures xs.map_values(f).take(i+1).flatten()==xs.map_values(f).take(i).flatten()+f(xs[i])
{
    let lines=xs.map_values(f);lines.take(i).lemma_flatten_push(lines[i]);
    assert(lines.take(i+1) =~= lines.take(i).push(lines[i]));
}


fn axioms<O:Output>(sh:&Show,t:&Tab,o:&mut O)->(r:std::io::Result<()>)
    requires old(o).valid(),sh.a.wire@,sh.knows(sh.state@),t.tables(sh.a),sh.state@==t.st@
    ensures r is Ok ==> final(o).valid() && final(o).origin()==old(o).origin() && final(o).target()==old(o).target() && { let s=sh.state@;
        final(o).text()==old(o).text()+s.axioms.map_values(|x:Tm|axiom_row(s,x,term_label(),ty_label())).flatten()
    }
{
    let a=sh.a;let ghost s=sh.state@;let ghost seq=s.axioms;
    let ghost f=|x:Tm|axiom_row(s,x,term_label(),ty_label());
    for i in 0..t.ax.len()
        invariant o.valid(),o.origin()==old(o).origin(),o.target()==old(o).target(),sh.a.wire@,sh.knows(sh.state@),sh.state@==t.st@,s==sh.state@,t.tables(a),a==sh.a,
            seq==s.axioms,seq.len()==t.ax.len(),f==(|x:Tm|axiom_row(s,x,term_label(),ty_label())),
            o.text()==old(o).text()+seq.map_values(f).take(i as int).flatten()
    {
        let mut line=String::new();
        let id=t.ax[i];
        assert(id<a.mv@.len() && s.axioms[i as int]==a.mv@[id as int]);
        line.push_str("  |- ");line.push_str(&render::statement_text(sh,id));
        line.push('\n');
        assert(line@ =~= f(seq[i as int]));
        o.put(&line)?;
        proof {prefix(seq,f,i as int);}
    }
    assert(seq.map_values(f).take(seq.len() as int) =~= seq.map_values(f));
    Ok(())
}

fn defs<O:Output>(sh:&Show,t:&Tab,o:&mut O)->(r:std::io::Result<()>)
    requires old(o).valid(),sh.a.wire@,sh.knows(sh.state@),t.tables(sh.a),sh.state@==t.st@
    ensures r is Ok ==> final(o).valid() && final(o).origin()==old(o).origin() && final(o).target()==old(o).target() && { let s=sh.state@;
        final(o).text()==old(o).text()+s.defs.map_values(|x:(Name,Tm)|def_row(s,x,term_label(),ty_label())).flatten()
    }
{
    let a=sh.a;let ghost s=sh.state@;let ghost seq=s.defs;
    let ghost f=|x:(Name,Tm)|def_row(s,x,term_label(),ty_label());
    for i in 0..t.defs.len()
        invariant o.valid(),o.origin()==old(o).origin(),o.target()==old(o).target(),sh.a.wire@,sh.knows(sh.state@),sh.state@==t.st@,s==sh.state@,t.tables(a),a==sh.a,
            seq==s.defs,seq.len()==t.defs.len(),f==(|x:(Name,Tm)|def_row(s,x,term_label(),ty_label())),
            o.text()==old(o).text()+seq.map_values(f).take(i as int).flatten()
    {
        let mut line=String::new();
        let id=t.defs[i].1;
        assert(id<a.mv@.len() && s.defs[i as int].1==a.mv@[id as int]);
        line.push_str("  ");line.push_str(&render::statement_text(sh,id));
        line.push('\n');
        assert(line@ =~= f(seq[i as int]));
        o.put(&line)?;
        proof {prefix(seq,f,i as int);}
    }
    assert(seq.map_values(f).take(seq.len() as int) =~= seq.map_values(f));
    Ok(())
}

fn types<O:Output>(sh:&Show,t:&Tab,o:&mut O)->(r:std::io::Result<()>)
    requires old(o).valid(),sh.a.wire@,sh.knows(sh.state@),t.tables(sh.a),sh.state@==t.st@
    ensures r is Ok ==> final(o).valid() && final(o).origin()==old(o).origin() && final(o).target()==old(o).target() && { let s=sh.state@;
        final(o).text()==old(o).text()+s.tydefs.map_values(|x:TyDefn|type_row(s,x,term_label(),ty_label(),label_text())).flatten()
    }
{
    let a=sh.a;let ghost s=sh.state@;let ghost seq=s.tydefs;
    let ghost f=|x:TyDefn|type_row(s,x,term_label(),ty_label(),label_text());
    for i in 0..t.tydefs.len()
        invariant o.valid(),o.origin()==old(o).origin(),o.target()==old(o).target(),sh.a.wire@,sh.knows(sh.state@),sh.state@==t.st@,s==sh.state@,t.tables(a),a==sh.a,
            seq==s.tydefs,seq.len()==t.tydefs.len(),f==(|x:TyDefn|type_row(s,x,term_label(),ty_label(),label_text())),
            o.text()==old(o).text()+seq.map_values(f).take(i as int).flatten()
    {
        let mut line=String::new();
        let d=&t.tydefs[i];assert(d.is(a,s.tydefs[i as int]));
        line.push_str("  ");line.push_str(&label(a,d.ty));line.push_str(": ");put_theorem(sh,&d.rth,&mut line);
        line.push('\n');
        assert(line@ =~= f(seq[i as int]));
        o.put(&line)?;
        proof {prefix(seq,f,i as int);}
    }
    assert(seq.map_values(f).take(seq.len() as int) =~= seq.map_values(f));
    Ok(())
}

fn named<O:Output>(sh:&Show,t:&Tab,o:&mut O,names:&[String])->(r:std::io::Result<usize>)
    requires old(o).valid(),sh.a.wire@,sh.knows(sh.state@),t.tables(sh.a),sh.state@==t.st@
    ensures r is Ok ==> final(o).valid() && final(o).origin()==old(o).origin() && final(o).target()==old(o).target() && { let s=sh.state@;
        final(o).text()==old(o).text()+presentation::named_rows(s,notation::wanted(names@)).map_values(|x:(Name,Thm)|named_row(s,x,term_label(),ty_label(),label_text())).flatten() && r->Ok_0==presentation::named_rows(sh.state@,notation::wanted(names@)).len()
    }
{
    let a=sh.a;let ghost s=sh.state@;let ghost seq=presentation::named_rows(s,notation::wanted(names@));
    let ghost f=|x:(Name,Thm)|named_row(s,x,term_label(),ty_label(),label_text());
    let rows=notation::selected_rows(t,a,names);
    for i in 0..rows.len()
        invariant o.valid(),o.origin()==old(o).origin(),o.target()==old(o).target(),sh.a.wire@,sh.knows(sh.state@),sh.state@==t.st@,s==sh.state@,t.tables(a),a==sh.a,
            seq==presentation::named_rows(s,notation::wanted(names@)),seq.len()==rows.len(),f==(|x:(Name,Thm)|named_row(s,x,term_label(),ty_label(),label_text())),
            o.text()==old(o).text()+seq.map_values(f).take(i as int).flatten(),
            rows@.map_values(|r:(u32,u32)|(a.nv@[r.0 as int],t.ths@[r.1 as int].v(a)))==seq,
            forall|j:int|0<=j<rows.len() ==> {let r=#[trigger] rows@[j];r.0<a.nv@.len() && r.1<t.ths.len()}
    {
        let mut line=String::new();
        let (n,k)=rows[i];let h=&t.ths[k as usize];
        assert(h.ok(a) && seq[i as int]==(a.nv@[n as int],h.v(a)));
        line.push_str("  ");line.push_str(&label(a,n));line.push_str(": ");put_theorem(sh,h,&mut line);
        line.push('\n');
        assert(line@ =~= f(seq[i as int]));
        o.put(&line)?;
        proof {prefix(seq,f,i as int);}
    }
    assert(seq.map_values(f).take(seq.len() as int) =~= seq.map_values(f));
    Ok(rows.len())
}

fn counts(shown:usize,ths:usize,axioms:usize,defs:usize,types:usize)->(line:String)
    ensures line@==summary(shown as nat,ths as nat,axioms as nat,defs as nat,types as nat)
{
    let mut line=String::new();line.push_str("\nvalid: ");put_count(&mut line,shown,"theorem");
    line.push_str(", ");put_count(&mut line,ths,"inference");
    line.push_str(", ");put_count(&mut line,axioms,"axiom");
    line.push_str(", ");put_count(&mut line,defs,"definition");
    line.push_str(", ");put_count(&mut line,types,"type");line.push('\n');
    assert(line@ =~= summary(shown as nat,ths as nat,axioms as nat,defs as nat,types as nat));
    line
}

#[verifier::rlimit(20)]
pub(super) fn write<O:Output>(v:&Valid,names:&[String],o:&mut O)->(r:std::io::Result<()>)
    requires old(o).valid()
    ensures r is Ok ==> final(o).valid() && final(o).origin()==old(o).origin() && final(o).target()==old(o).target() && final(o).text()==old(o).text()+report(v.state(),notation::wanted(names@),term_label(),ty_label(),label_text())
{
    proof {use_type_invariant(v);v.table_state();}
    let t=&v.tab;let sh=Show::signature(&v.e.ar,t);
    o.put("Axioms:\n")?;axioms(&sh,t,o)?;
    o.put("\nDefinitions:\n")?;defs(&sh,t,o)?;
    o.put("\nTypes:\n")?;types(&sh,t,o)?;
    o.put("\nTheorems:\n")?;let shown=named(&sh,t,o,names)?;
    let line=counts(shown,t.ths.len(),t.ax.len(),t.defs.len(),t.tydefs.len());
    o.put(&line)?;
    assert(o.text() =~= old(o).text()+report(v.state(),notation::wanted(names@),term_label(),ty_label(),label_text()));
    Ok(())
}
}
