module

public import J2.Fourteen360.Dilation
public import J2.Fourteen360.Corner

/-! # Normalizing the leading terms and the first nonconstant coefficient -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

theorem Actual.dilate (h : Actual F G L) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Actual (scale a b 1 F) (scale c b 1 G) L := by
  refine ⟨by simpa only [mul_one] using h.toRows.scale a b c 1,?_,?_,?_,h.unit⟩
  all_goals simp [scale,h.left,h.right,h.top,ha,hb,hc]

theorem Actual.angle [CharZero K] (h : Actual F G L) (hl : F 0 0 = 1) (hr : G 0 0 = 1) :
    CornerData F G := by
  refine ⟨⟨hl,hr,?_⟩,width h.first,height h.second,h.top⟩
  intro k hk
  have he := h.jac k 0 (by omega) (by decide)
  rw [rightSide,ite_eq_right (by omega),leftSide,delay,mul_zero,add_zero] at he
  apply mul_left_cancel₀ (show (-3:K) ≠ 0 by norm_num)
  rw [mul_zero,← he]
  simp only [Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,coeffs,jacWeight,kernel,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem Actual.normalize [CharZero K] (h : Actual F G L) :
    ∃ A B : Series K, Actual A B L ∧ A 0 0 = 1 ∧ B 0 0 = 1 ∧ A 1 0 = 1 := by
  let U := scale (F 0 0)⁻¹ 1 1 F
  let V := scale (G 0 0)⁻¹ 1 1 G
  have hv : Actual U V L := h.dilate (inv_ne_zero h.left) one_ne_zero (inv_ne_zero h.right)
  have hl : U 0 0 = 1 := by simp [U,scale,h.left]
  have hr : V 0 0 = 1 := by simp [V,scale,h.right]
  have hn := (hv.angle hl hr).nonzero
  exact ⟨_,_,hv.dilate one_ne_zero (inv_ne_zero hn) one_ne_zero,
    by simp [scale,hl],by simp [scale,hr],by simp [scale,hn]⟩

end J2.Fourteen360
