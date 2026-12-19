module

public import J2.CommonRow.Exterior

/-! # Lowering the exterior slope using the common index -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {z J : K} {f : K[X]}
    {r s D c B i n l k : ℕ} {w : Weight}

/-- A face on which the common index and the original equation together
force every exterior root to have full multiplicity. -/
structure Exterior (r s D c B i l : ℕ) (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face r s D c B P Q f J where
  index : Index r s D ((r+s)*D-c) P Q f i
  height : D = B*l
  gap : l < c
  mixed : ∃ z : K, 0 < f.rootMultiplicity z ∧ f.rootMultiplicity z < B
  step : ∀ j : ℕ, (↑(r*D:ℕ):ℤ) ∣ (↑(s*D:ℕ):ℤ)*j →
    (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*j → (↑(r*D:ℕ):ℤ) ∣ (i:ℤ)*j → r*B ∣ j

namespace Exterior
variable (h : Exterior r s D c B i l P Q f J)
include h

theorem shift (hk : 0 < k) (z : K) :
    Exterior r s D c B i l (subst (x K) (shiftY k z) P) (subst (x K) (shiftY k z) Q) f J :=
  ⟨shear_face h.toFace hk z,h.index.shear hk z,h.height,h.gap,h.mixed,h.step⟩

theorem positive : 0 < r*B ∧ 0 < l := by
  have hd := h.dp
  rw [h.height,mul_pos_iff_of_pos_left] at hd
  · obtain ⟨z,hz,hz'⟩ := h.mixed
    exact ⟨Nat.mul_pos (Nat.zero_lt_of_lt h.left) (hz.trans hz'),hd⟩
  obtain ⟨z,hz,hz'⟩ := h.mixed
  exact hz.trans hz'

theorem vertex : idx 0 (r*B) ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.first,← h.degree,← natDegree_pow,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ h.monic.ne_zero)

theorem tall : Tall P (↑(r*D:ℕ)) c (f^r) := by
  obtain ⟨z,hz,hz'⟩ := h.mixed
  have hr := Nat.zero_lt_of_lt h.left
  have hc := h.positive.2.trans h.gap
  have hn := pow_ne_zero r h.monic.ne_zero
  refine ⟨Nat.cast_pos.mpr (Nat.mul_pos hr h.dp),Nat.cast_pos.mpr hc,layer_border h.first hn _,
    not_full_of_order hn (z := z) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero]; exact Nat.mul_pos hr hz
  · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; exact Nat.mul_lt_mul_of_pos_left hz' hr
  rw [natDegree_pow,h.degree,h.height,← mul_assoc,← Nat.cast_mul,mul_comm c]
  exact_mod_cast Nat.mul_lt_mul_of_pos_left h.gap h.positive.1

variable [CharZero K] [IsAlgClosed K]

theorem pure (hw : 0 < w 0) (ha : l*w 0 < w 1)
    (hp : Level w P (r*B)) : ∃ z : K, PureRow w P (r*B) z := by
  have hy := (mul_pos (Nat.cast_pos.mpr h.positive.2) hw).trans ha
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hn := ht.faceCol_ne hw.ne'
  have hd := hp.faceCol_degree h.vertex hw hy
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by
    exact degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h.positive.1.ne'))
  have hl : w 0*↑(r*D:ℕ) < ↑(r*B:ℕ)*w 1 := by
    rw [h.height,← mul_assoc,Nat.cast_mul,mul_comm (w 0),mul_assoc]
    exact mul_lt_mul_of_pos_left ha (Nat.cast_pos.mpr h.positive.1)
  have hu := h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation
  obtain ⟨h₁,h₂⟩ := hu.2 hy hw.ne' hl ht z
  have h₃ := h.index.outside h.toFace h.tall hy hw.ne' hl ht z
  have hh := Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr hz) (h.step _ h₁ h₂ h₃)
  exact ⟨z,full_multiplicity hn hd (le_antisymm ((order_le_degree _ _).trans_eq hd) hh)⟩

theorem lower_rows (A : Plane K → Plane K → Prop)
    (next : ∀ {F G : Plane K} {j : ℕ} (z : K), l < j → PureRow (dir 1 j) F (r*B) z → A F G →
      A (subst (x K) (shiftY j z) F) (subst (x K) (shiftY j z) G))
    (init : A P Q) (hk : l ≤ k) (hp : Level (dir 1 k) P (r*B)) :
    ∃ U V, Exterior r s D c B i l U V f J ∧ A U V ∧
      Level (dir 1 l) U (r*B) ∧ Level (dir 1 l) V (s*B) := by
  induction k,hk using Nat.le_induction generalizing P Q with
  | base =>
    have hg := (h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
      h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation).1
    rw [h.height,← mul_assoc,← mul_assoc] at hg
    exact ⟨P,Q,h,init,hp,hg.bound_at h.positive.1 h.positive.2 h.vertex
      (fun hz => pow_ne_zero _ h.monic.ne_zero (by rw [← h.second,hz,map_zero])) hp⟩
  | succ u hu ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one,mul_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := u+1) (by simp)
    have hh := h.shift (by omega : 0 < u+1) z
    refine ih hh (next z (by omega) hz init) (advance hb hm h.positive.1 (by simp) rfl (by simp) ?_)
    intro a b h₁ h₂ h₃
    apply hh.pure _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : (l:ℤ) ≤ u := by omega
      nlinarith

theorem lower (A : Plane K → Plane K → Prop)
    (next : ∀ {F G : Plane K} {j : ℕ} (z : K), l < j → A F G →
      A (subst (x K) (shiftY j z) F) (subst (x K) (shiftY j z) G))
    (init : A P Q) (hk : l ≤ k) (hp : Level (dir 1 k) P (r*B)) :
    ∃ U V, Exterior r s D c B i l U V f J ∧ A U V ∧
      Level (dir 1 l) U (r*B) ∧ Level (dir 1 l) V (s*B) := by
  exact h.lower_rows A (fun z hj _ => next z hj) init hk hp

end Exterior

end J2.CommonRow
