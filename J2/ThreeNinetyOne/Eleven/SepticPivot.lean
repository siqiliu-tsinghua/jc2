module

public import J2.ThreeNinetyOne.Eleven.SingleBundle
public import J2.ThreeNinetyOne.Eleven.SepticPattern

/-! # Reading a coordinate before imposing the last linear constraint -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Single.Wide Check.LinearMod Tangent

variable [CharP (ResidueField O) 7]
    {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}
    {L : Layout} {fr : Scale O σ d n x gs} {l' : List ℕ}

/-- Only rows with a nonzero multiplier in this row of the left inverse
need to vanish. This lets us first determine one coordinate and then
activate a further row using a nonlinear identity. -/
theorem force_entry (f : ℕ → Wide.Layer L)
    (hw : Wide.Window O σ d L l') (hc : ∀ i : Fin n, (f i).checked gs l') (a b : ℕ → ℕ)
    (he : ∀ i j : Fin n, (Single.matrix gs (fun k => (f k).unpack l') i j-packed b i j) % 7 = 0)
    (hinv : ∀ i j : Fin n, (product n (packed a) (packed b) i j-identity i j) % 7 = 0)
    (hi : i < n) (h : ∀ j < n, packed a i j ≠ 0 → Wide.Tracks fr (f j) 0) : x i = 0 := by
  have h₁ : action n (packed a) (action n (packed b) x) i = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    by_cases hz : packed a i j = 0
    · rw [hz,Int.cast_zero,zero_mul]
    have hu := hc ⟨j,hj'⟩
    have hv := ((h j hj' hz).vanish hw hu).read hu.2.2.2
    rw [← Check.LinearMod.change (p:=7) he hj' x]
    apply mul_eq_zero_of_right
    simpa only [action,Single.matrix,Int.cast_natCast] using hv
  rw [action_comp,Check.LinearMod.change (p:=7) hinv hi x] at h₁
  simpa [action,identity,hi] using h₁

theorem times_ratio (fr : Scale O σ d n x gs) (hi : i < n) (ha : Red O a 0)
    (hd : Red O (d*a) (x i)) (hb : Red O b (j:ResidueField O)) :
    Wide.Tracks fr (Wide.input L 0 [] (scaleWord j (Tangent.axis i))) (a*b) := by
  refine ⟨?_,_,bundle_ok _ _ [],?_,_,(Packs.axis x hi).scale _,?_⟩
  · simpa only [Wide.input,Int.cast_zero,zero_mul] using ha.mul hb
  · simpa only [Wide.input,Int.cast_zero,named,List.map_nil,Check.eval] using Red.zero O
  simpa only [named,List.map_nil,Check.eval,sub_zero,Int.cast_natCast,mul_assoc,
    mul_comm (x i)] using hd.mul hb

end Septic

end J2.ThreeNinetyOne.Eleven
