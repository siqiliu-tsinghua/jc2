module

public import J2.ThreeNinetyEight.EightExtra
public import J2.Poles.ReverseFace
import J2.Transfer.Return
import J2.Crossing.Direct
import J2.Poles.ResidueCap

/-! # The order modulo three survives every integral translation before width four -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

open scoped Classical

/-- The reverse table and the face at the other end are related by inversion.
Only the first coordinate needs to be recovered from the reverse table. -/
def Mirror (P : Plane K) : Prop :=
  ∃ (U V : Plane K) (f : K[X]) (J : K),
    Face 2 3 3 2 33 U V f J ∧ f.rootMultiplicity 0 = 1 ∧
    Bound (dir 1 4) U 270 ∧ reindex (dir 1 4) 270 1 U = P

omit [CharZero K] [IsAlgClosed K] in
theorem Input.mirror (t : Input P Q f J) (h0 : f.rootMultiplicity 0 = 1) :
    Mirror (atInfinity 264 P) := by
  have hu : Bound (J2.mixed 3 1) P 6 := by
    rw [show J2.mixed 3 1 = dir (-1) 3 by funext i; fin_cases i <;> simp]
    exact t.upper
  obtain ⟨h,h'⟩ := t.infinity.return_edge hu
  change Bound (dir 1 4) (atInfinity 264 P) 270 at h
  change reindex (dir 1 4) 270 1 (atInfinity 264 P) = reindex (J2.mixed 3 1) 6 1 P at h'
  rw [show J2.mixed 3 1 = dir (-1) 3 by funext i; fin_cases i <;> simp] at h'
  exact ⟨_,_,_,_,t.face,h0,by unfold left; rw [← h']; exact h.invert_level,by
    show reindex (dir 1 4) 270 1 (left P) = _
    unfold left
    rw [← h',h.invert_twice]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Mirror.shift (h : Mirror P) (hi : i < 4) (z : K) :
    Mirror (subst (x K) (shiftY i z) P) := by
  obtain ⟨U,V,g,a,hg,h0,hu,rfl⟩ := h
  let p := C z*X^(4-i)
  have hp : p.eval 0 = 0 := by simp [p,zero_pow (show 4-i ≠ 0 by omega)]
  refine ⟨_,_,_,_,hg.move hp,h0,?_,?_⟩
  · rw [show translateY p = subst (x K) (shiftY (4-i) z) by simp [p,translateY,shiftY]]
    exact hu.subst (bound_x _ _) (bound_shiftY (by simp) _)
  · rw [show translateY p = subst (x K) (shiftY (4-i) z) by simp [p,translateY,shiftY]]
    exact hu.reverse_shift (by omega) z

theorem Mirror.order (h : Mirror P) (hi : i*66 < j*264) (hj : 0 < j)
    (hp : Top (inward i j) P (-((i:ℤ)*66))) (z : K) :
    3 ∣ (col (front P 66 i j)).rootMultiplicity z := by
  obtain ⟨U,V,g,a,hg,h0,hu,rfl⟩ := h
  have hn := pow_ne_zero 2 hg.monic.ne_zero
  have ht : Tall U 6 2 (g^2) := by
    refine ⟨by decide,by decide,layer_border hg.first hn _,not_full_of_order hn (z := 0) ?_ ?_,?_⟩
    · rw [order_pow hg.monic.ne_zero,h0]; decide
    · rw [order_pow hg.monic.ne_zero,natDegree_pow,hg.degree,h0]; decide
    rw [natDegree_pow,hg.degree]; decide
  obtain ⟨hy,he⟩ := hu.reverse_face hp (by omega)
  have ho := ht.outer (F := 9) (layer_border hg.second (pow_ne_zero 3 hg.monic.ne_zero) _)
    hg.jn (by decide) hg.equation
  have hd := (ho.2 (by simp; omega) (by simp; omega) (by simp; omega) hy z).2
  rw [he] at hd
  change (6:ℤ) ∣ 2*↑((col (front _ 66 i j)).rootMultiplicity z) at hd
  omega

end J2.ThreeNinetyEight.Extra
