//! A failed allocation or reference check carries its observed count.
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum CapacityTable { Names, Types, Terms, Inferences, Definitions, Claims }

#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Capacity {
    Interned(CapacityTable,usize),
    MemoGeneration(u64),
    OrdinaryReferences(CapacityTable,usize),
    CompactReferences(CapacityTable,usize),
}

impl Capacity {
    pub open spec fn reached(self)->bool {
        match self {
            Self::Interned(_,n)=>n>=0xffff_fff0,
            Self::MemoGeneration(n)=>n==u64::MAX,
            Self::OrdinaryReferences(_,n)=>n>u32::MAX as nat+1,
            Self::CompactReferences(_,n)=>n>u32::MAX as nat,
        }
    }
}

}

impl std::fmt::Display for Capacity {
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        match self {
            Self::Interned(t,n)=>write!(f,"interned {t:?} at {n} rows"),
            Self::MemoGeneration(n)=>write!(f,"memoization generation {n}"),
            Self::OrdinaryReferences(t,n)=>write!(f,"ordinary {t:?} at {n} rows"),
            Self::CompactReferences(t,n)=>write!(f,"compact {t:?} at {n} rows"),
        }
    }
}
