module

public import J2.SeventeenPair.Scale
public import J2.CommonRow.InnerBox
import J2.Double.Normalize

/-! # Place the two faces of a common row in a single chart -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

open CommonRow

theorem shifted (h : Inner 1 2 m U P) (z : K) :
    ∃ a : K, a ≠ 0 ∧ zoom 1 1 (MvPolynomial.C a*subst (x K) (shiftY 1 z) U) =
      x K^m*ramify 2 (center z P) := by
  have hs : Inner 1 2 m (subst (x K) (shiftY 1 z) U) (center z P) := by
    simpa only [shiftY,mul_zero,add_zero,pow_zero,mul_one,center] using h.shift z 0
  obtain ⟨a,ha,he⟩ := hs.link
  have hb := hs.width
  unfold Cluster.focus at he
  rw [Nat.cast_one,one_mul] at hb he
  refine ⟨a,ha,?_⟩
  rw [map_mul,show zoom 1 1 (MvPolynomial.C a) = MvPolynomial.C a by simp [zoom],
    zoom_eq (a := 1) (b := 1) (m := m) hb,mul_left_comm]
  rw [← he]
  rfl

theorem connect (h : Joined 2 3 33 5 33 1 2 21 U V P Q F) (z : K) :
    ∃ A B, Gap 33 1 21 33 5 A B (ramify 2 (center z P)) (ramify 2 (center z Q)) ∧
      ∀ w : K, (border A).rootMultiplicity w = 2*F.rootMultiplicity w := by
  obtain ⟨J,hj⟩ := h.outer
  have ht := shear_face hj (by decide : 0 < 1) z
  obtain ⟨a,ha,he⟩ := shifted h.first z
  obtain ⟨b,hb,hf⟩ := shifted h.second z
  let A := MvPolynomial.C a*subst (x K) (shiftY 1 z) U
  let B := MvPolynomial.C b*subst (x K) (shiftY 1 z) V
  have hA : border A = C a*F^2 := by unfold A; rw [map_mul,border_C,ht.first]
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 ht.monic.ne_zero)
  have ho (w : K) : (border A).rootMultiplicity w = 2*F.rootMultiplicity w := by
    rw [hA,rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,order_pow ht.monic.ne_zero]
  have hd : Bound (dir 1 1) (shiftY 1 z) ((dir 1 1) 1) := bound_shiftY (by decide) z
  refine ⟨A,B,⟨(h.left.subst (bound_x K _) hd).C_mul a,(h.right.subst (bound_x K _) hd).C_mul b,
    by rw [hA]; exact hn,?_,by rw [ho,h.zero],⟨a*b*J,mul_ne_zero (mul_ne_zero ha hb) ht.jn,?_⟩,
    he,hf⟩,ho⟩
  · rw [hA,natDegree_C_mul ha,natDegree_pow,ht.degree]
  unfold A B
  rw [localJac_scale,ht.equation,← mul_assoc,← map_mul]

variable [CharZero K] [IsAlgClosed K]

theorem exclude (h : Joined 2 3 33 5 33 1 2 21 U V P Q F)
    (g : Seventeen.Marked 21 (center z P) (center z Q) f J)
    (hr : r ≠ 0) (h₂ : f.rootMultiplicity r = 2) (hw : w ≠ 0)
    (h₁ : F.rootMultiplicity w = 6) (h₃ : F.rootMultiplicity (-w) = 6) : False := by
  obtain ⟨A,B,hh,ho⟩ := connect h z
  obtain ⟨_,_,_,_,_,_,t,s,hg⟩ := normalize hh g hr h₂ hw (by rw [ho,h₁]) (by rw [ho,h₃])
  exact t.impossible s hg

end J2.SeventeenPair
