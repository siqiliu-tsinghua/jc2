module

public import J2.TwoTwenty.Quartic
public import J2.Light.Variance

/-! # The three constraints on the leading rows at the physical axis -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {r s : ℕ} {δ J : K}

def layer (r : ℕ) (P : Plane K) (i : ℕ) := reflect (r*5) (coeffX P i)

@[simp] theorem layer_zero (r : ℕ) (P : Plane K) : layer r P 0 = head r P := by
  rw [layer,coeffX_zero,head]

structure Physical (r : ℕ) (δ : K) (f F H b : Polynomial K) : Prop where
  origin : b.coeff 0 = -1
  first : X^5 ∣ F + (r:Polynomial K)*(b-C (δ/2)*X)*f
  variance : X^10 ∣ 2*(r:Polynomial K)*f*H-((r:Polynomial K)-1)*F^2
  fourth : quartic ((δ/2)^2) (b.coeff 1) (b.coeff 2) (b.coeff 3) (b.coeff 4) = 0

theorem Form.physical [CharZero K] [IsAlgClosed K] (h : Form r s P Q δ J)
    (hrs : r+s = 7) (hr : r = 2 ∨ r = 3) :
    ∃ b, Physical r δ (head r P) (layer r P 1) (layer r P 2) b := by
  obtain ⟨p,hp,h₁,h₂⟩ := h.arc hrs hr
  have he := TwoTwenty.fourth h hrs h₁ h₂
  obtain ⟨hu,hv⟩ := Light.variance (a := 5) (p := p) (outer_bounds r P).right (by omega) h₁
  have ht (i : ℕ) (hi : i ≤ r) : slice (outer r P) (r-i) = layer r P i :=
    h.left.outer_row hi
  have ht₀ : slice (outer r P) r = head r P := by simpa using ht 0 (by omega)
  rw [ht 1 (by omega),ht₀] at hu
  rw [ht 1 (by omega),ht 2 (by omega),ht₀] at hv
  let b := p+C (δ/2)*X
  have hb : b.coeff 0 = -1 := by simp [b,coeff_zero_eq_eval_zero,hp]
  have hb' : b-C (δ/2)*X = p := add_sub_cancel_right _ _
  refine ⟨b,hb,by rw [hb']; exact hu,hv,centered_fourth hb ?_⟩
  rw [hb',mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  exact he

end J2.TwoTwenty
