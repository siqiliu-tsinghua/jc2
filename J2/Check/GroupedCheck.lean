module

public import J2.Check.GroupedBlocks
public import Mathlib.Tactic.Eval

/-! # Checking a grouped sum in a certificate

The cut points are indices in the list of groups. The interpreter supplies
only the proposed suffixes. Starting at the last cut, the kernel verifies
each addition into the already checked suffix.
-/

@[expose] public section
namespace J2.Check

scoped macro "verify_grouped " ps:ident gs:ident " [" cuts:num,* "]" : tactic => do
  let mut proof ← `(term| by as_aux_lemma => decide +kernel)
  let offsets := #[Lean.Syntax.mkNumLit "0"] ++ cuts.getElems
  for j in [1:offsets.size] do
    let i := offsets.size - j
    let a := offsets[i-1]!
    let b := offsets[i]!
    let n := Lean.Syntax.mkNumLit (toString (b.getNat - a.getNat))
    proof ← `(term| grouped_step (i := $a) (ps := $ps) (gs := $gs)
      (t := eval% grouped $ps (List.drop $b $gs)) $n $proof
      (by as_aux_lemma => decide +kernel))
  `(tactic| (have h : grouped $ps $gs = (eval% grouped $ps $gs) := $proof
             rw [h]
             as_aux_lemma => decide +kernel))

end J2.Check
