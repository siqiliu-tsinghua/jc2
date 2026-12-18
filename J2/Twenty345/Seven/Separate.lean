module

public import J2.Twenty345.Seven.Last

/-! # The outermost scale is already the final cluster -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]
variable {U : Polynomial A}

theorem separate (h : Patch s x m u) (hs : Cluster s m)
    (l : Law s x m B) (hb : B.natDegree ≤ 1) (p : Align s x m B U) (hd : U.natDegree ≤ 1) :
    u ∣ 7 ∧ ∃ z, Last s x m B U z := by
  induction s using Finset.strongInductionOn generalizing x u B U with
  | _ s ih =>
    by_cases hu : u ∣ 7
    · exact ⟨hu,last h hs hu l hb p hd⟩
    obtain ⟨z,hz,he,_⟩ := hs.locate h
    let t := fibre s (red x) z
    have g := hs.child h hu (t := t) (z := z) rfl he
    have hl := g.lower
    have hw := g.size
    obtain ⟨y,a,d,v,f,hv,r⟩ := h.down (t := t) (z := z) rfl (by omega)
    obtain ⟨b,E,l',lE⟩ := l.down (t := t) (z := z) rfl f (by omega)
    obtain ⟨V,hV,hp⟩ := p.down (t := t) (z := z) rfl f (by omega) l'
    have hh : t.card < s.card := h.spread.small z
    obtain ⟨_,_,hn⟩ := ih t ⟨fibre_sub _ _ _,fun e => hh.not_ge (Finset.card_le_card e)⟩
      r g lE ((l'.degree f.ne).le.trans hb) hp (hV.le.trans hd)
    have := hn.triples
    have := hs.size
    have := hs.triple
    omega

omit [CharP (ResidueField A) 7] in
theorem Last.degree (h : Last s x m B U z) (hd : U.natDegree ≤ 1) : U.natDegree = 1 := by
  obtain ⟨c,hc,hc'⟩ := h.next
  have hh := natDegree_map_le (p := U) (f := residue A)
  rw [hc',natDegree_C_mul hc,natDegree_X_sub_C] at hh
  omega

end J2.Twenty345.Seven
