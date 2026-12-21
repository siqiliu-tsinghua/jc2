module

public import J2.ThreeNinetyOne.Eleven.SinglePrune

/-! # A nontrivial vector of residues of the scaled errors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

theorem nontrivial [IsAlgClosed K] [CharZero K] (w : ℕ → K)
    (hn : 0 < n) (h₀ : w 0 = 7) (O : ValuationSubring K) :
    ∃ d, ∃ x : ℕ → ResidueField O, (∀ i < n, Red O (d*w i) (x i)) ∧ ∃ i < n, x i ≠ 0 := by
  let v (i : Fin n) := w i
  have hw : v ⟨0,hn⟩ ≠ 0 := by change w 0 ≠ 0; rw [h₀]; norm_num
  obtain ⟨d,_,hm,i,hi⟩ := weighted O v (fun _ => 1) (fun _ => Nat.one_pos) ⟨_,hw⟩
  simp only [pow_one] at hm hi
  let W (j : Fin n) : O := ⟨v j*d,hm j⟩
  let x (j : ℕ) := if hj : j < n then residue O (W ⟨j,hj⟩) else 0
  refine ⟨d,x,fun j hj => ⟨W ⟨j,hj⟩,mul_comm _ _,by simp [x,hj]⟩,i,i.isLt,?_⟩
  simp [x,i.isLt,show W i = 1 from Subtype.ext hi]

theorem Scale.track (fr : Scale O σ d n x gs) {r : Expansion}
    (ha : Red O a r.c) (hc : origin r.ref = r.c) (hi : i < n)
    (ha' : r.lin = Tangent.axis i) (hr : Red O (d*(a-Check.eval σ r.ref)) (x i)) :
    Follows fr r a := by
  refine ⟨ha,?_,_,by rw [ha']; exact Packs.axis x hi,hr⟩
  rw [← hc]
  exact red_origin fr.small _

theorem Scale.axis (fr : Scale O σ d n x gs) (hi : i < n) (he : x i = 0) :
    Follows fr ⟨0,[],Tangent.axis i⟩ 0 := by
  apply fr.track (by simp; exact Red.zero O) rfl hi rfl
  simpa only [Check.eval,sub_zero,mul_zero,he] using Red.zero O

theorem Scale.exact (fr : Scale O σ d n x gs) {r : Expansion}
    (hc : origin r.ref = r.c) (hl : r.lin = lit 0) (ha : Check.eval σ r.ref = a) :
    Follows fr r a := by
  have hr := red_origin fr.small r.ref
  rw [hc] at hr
  exact ⟨ha ▸ hr,hr,_,by rw [hl]; exact Packs.zero _ _,by
    rw [ha,sub_self,mul_zero]; exact Red.zero O⟩

end Single

end J2.ThreeNinetyOne.Eleven
