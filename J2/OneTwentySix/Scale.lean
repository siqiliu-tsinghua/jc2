module

public import J2.OneTwentySix.Edge
public import J2.HundredEight.FourTerminal

/-! # Normalization of both bottom coefficients in the fivefold chart -/

@[expose] public section
noncomputable section
namespace J2.OneTwentySix
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {i j e : ℕ} {z p q J t : K}

structure Sheet (e : ℕ) (P : Plane K) (z p : K) : Prop extends Region e P where
  pn : p ≠ 0
  edge : ∀ i j : ℕ, i+2*j = 14*e → entry P i j =
    if 5*e ≤ j then p*z^(7*e-j)*((2*e).choose (j-5*e) : K) else 0

theorem Band.sheet (h : Band e P z) : Sheet e P z 1 := by
  refine ⟨⟨h.upper,h.lower⟩,one_ne_zero,?_⟩
  intro i j he
  rw [h.edge i j he,facePoly,mul_pow,← pow_mul,← pow_mul,coeff_X_pow_mul',coeff_X_add_C_pow]
  split
  · rw [show 2*e-(j-5*e) = 7*e-j by omega,one_mul]
  · rfl

theorem Sheet.adjust (h : Sheet e P z p) (hz : z ≠ 0) (ht : t ≠ 0) {a : K} (ha : a ≠ 0) :
    Sheet e (dilate t (z*t^2) a P) 1 (a*t^(14*e)*z^(7*e)*p) := by
  refine ⟨⟨h.upper.dilate _ _ _,h.lower.dilate _ _ _⟩,
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ ht)) (pow_ne_zero _ hz)) h.pn,?_⟩
  intro i j he
  rw [entry_dilate,h.edge i j he]
  split
  · have h₁ : t^i*(t^2)^j = t^(14*e) := by rw [← pow_mul,← pow_add,he]
    have h₂ : z^j*z^(7*e-j) = z^(7*e) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [mul_pow,one_pow,← h₁,← h₂]
    ring
  · rw [mul_zero]

theorem Sheet.corner (h : Sheet e P 1 p) :
    entry P (4*e) (5*e) = p := by
  rw [h.edge _ _ (by omega),ite_eq_left le_rfl]
  simp

structure Frame (P Q : Plane K) (p q : K) : Prop where
  fst : Sheet 2 P 1 p
  snd : Sheet 3 Q 1 q
  p₀ : entry P 2 1 = 1
  q₀ : entry Q 2 0 = 1
  jacobian : jac P Q = MvPolynomial.C (-2)*x K^3

variable [CharZero K]

theorem first_term (hp : Region 2 P) (hq : Region 3 Q)
    (hj : jac P Q = MvPolynomial.C J*x K^3) : J = -2*entry P 2 1*entry Q 2 0 := by
  have he := congrArg (fun f : Polynomial K => f.coeff 0) (equation hp hq hj)
  have h₀ : (endRow 2 P).coeff 0 = 0 := by
    by_contra hn
    obtain ⟨_,he,_⟩ := hp.support hn
    omega
  simp only [coeff_sub,mul_assoc,coeff_ofNat_mul,coeff_product,Finset.sum_range_one,Nat.sub_zero,coeff_derivative,Nat.zero_add,h₀,
    coeff_C_zero] at he
  rw [endRow_coeff P (by decide : 3*2 = 2*2+2*1),endRow_coeff Q (by decide : 3*2 = 2*3+2*0)] at he
  norm_num at he
  linear_combination (-1/3)*he

theorem adjust (hp : Sheet 2 P z p) (hq : Sheet 3 Q z q) (hz : z ≠ 0) (hJ : J ≠ 0)
    (hj : jac P Q = MvPolynomial.C J*x K^3) (ht : t ≠ 0) :
    ∃ U V : Plane K, ∃ a b : K, Frame U V a b ∧
      entry U 4 4 = t^8*z^3*entry P 4 4 / entry P 2 1 := by
  rw [first_term hp.toRegion hq.toRegion hj] at hJ
  have hu := right_ne_zero_of_mul (left_ne_zero_of_mul hJ)
  have hv := right_ne_zero_of_mul hJ
  let a := (t^2*(z*t^2)*entry P 2 1)⁻¹
  let b := (t^2*entry Q 2 0)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (by exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht)
    (mul_ne_zero hz (pow_ne_zero _ ht))) hu)
  have hb : b ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero _ ht) hv)
  have h₁ := hp.adjust hz ht ha
  have h₂ := hq.adjust hz ht hb
  have h₃ : entry (dilate t (z*t^2) a P) 2 1 = 1 := by
    rw [entry_dilate,pow_one,mul_assoc]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero hz (pow_ne_zero _ ht))) hu)
  have h₄ : entry (dilate t (z*t^2) b Q) 2 0 = 1 := by
    rw [entry_dilate,pow_zero,mul_one,mul_assoc]
    exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ht) hv)
  refine ⟨_,_,_,_,⟨h₁,h₂,h₃,h₄,?_⟩,?_⟩
  · have H := jac_dilate hj t (z*t^2) a b
    have he := first_term h₁.toRegion h₂.toRegion H
    rw [he,h₃,h₄,mul_one,mul_one] at H
    exact H
  · rw [entry_dilate]
    unfold a
    field_simp

end J2.OneTwentySix
