module

public import J2.ThreeEightyFour.TwelveCertificate
public import J2.ThreeEightyFour.TwelveClock

/-! # Reading the two finite square roots without division -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve.Jet
open Polynomial Check.Exact

variable {K : Type*} [Field K] {R B : K[X]} {u x y : K}

theorem sum_coeff (h : X^7 ∣ R^2-B) (i : ℕ) (hi : i ≤ 6) :
    ∑ j ∈ Finset.range (i+1), R.coeff j*R.coeff (i-j) = B.coeff i := by
  have he := X_pow_dvd_iff.mp h i (by omega)
  rw [coeff_sub,sub_eq_zero,pow_two,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => R.coeff j*R.coeff k)] at he
  exact he

@[simp] theorem one_value (x y u : K) : Form.eval x y u 1 = 1 := by
  rw [Form.eval_ofNat,Nat.cast_one]

@[simp] theorem two_value (x y u : K) : Form.eval x y u 2 = 2 := by
  rw [Form.eval_ofNat];norm_num

theorem low (h : X^7 ∣ R^2-B) :
    B.coeff 0 = R.coeff 0^2 ∧ B.coeff 1 = 2*R.coeff 0*R.coeff 1 := by
  have h₀ := sum_coeff h 0 (by decide)
  have h₁ := sum_coeff h 1 (by decide)
  norm_num [Finset.sum_range_succ] at h₀ h₁
  constructor
  · linear_combination -h₀
  linear_combination -h₁

theorem scaled_eq {a t b c : Form} (h : X^7 ∣ R^2-B) (hd : B.natDegree = 3)
    (ha : Form.eval x y u a = R.coeff 0) (ht : Form.eval x y u t = R.coeff 1)
    (hb : Form.eval x y u b = B.coeff 2) (hc : Form.eval x y u c = B.coeff 3)
    (i : ℕ) (hi : i ≤ 6) :
    Form.eval x y u (scaled a t b c i) = (2*R.coeff 0)^5*R.coeff i := by
  have e2 := sum_coeff h 2 (by decide)
  have e3 := sum_coeff h 3 (by decide)
  have e4 := sum_coeff h 4 (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < 4 by omega)] at e4
  have e5 := sum_coeff h 5 (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < 5 by omega)] at e5
  have e6 := sum_coeff h 6 (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < 6 by omega)] at e6
  norm_num [Finset.sum_range_succ] at e2 e3 e4 e5 e6
  have h2 : Form.eval x y u (two t b) = (2*R.coeff 0)^1*R.coeff 2 := by
    unfold two
    simp only [Form.eval_sub,Form.eval_prod,ht,hb]
    linear_combination -(2*R.coeff 0)^0*e2
  have h3 : Form.eval x y u (three a t b c) = (2*R.coeff 0)^2*R.coeff 3 := by
    unfold three
    simp only [Form.eval_sub,Form.eval_prod,two_value,ht,ha,hc,h2]
    linear_combination -(2*R.coeff 0)^1*e3
  have h4 : Form.eval x y u (four a t b c) = (2*R.coeff 0)^3*R.coeff 4 := by
    unfold four
    simp only [Form.eval_sub,Form.eval_prod,Form.eval_neg,two_value,ht,h3,h2]
    linear_combination -(2*R.coeff 0)^2*e4
  have h5 : Form.eval x y u (five a t b c) = (2*R.coeff 0)^4*R.coeff 5 := by
    unfold five
    simp only [Form.eval_sub,Form.eval_prod,Form.eval_neg,two_value,ht,h4,h2,h3]
    linear_combination -(2*R.coeff 0)^3*e5
  have h6 : Form.eval x y u (six a t b c) = (2*R.coeff 0)^5*R.coeff 6 := by
    unfold six
    simp only [Form.eval_sub,Form.eval_prod,Form.eval_neg,two_value,ht,h5,h2,h4,h3]
    linear_combination -(2*R.coeff 0)^4*e6
  interval_cases i <;> simp only [scaled,Form.eval_prod,Form.eval_power,two_value,
    ha,ht,h2,h3,h4,h5,h6] <;> ring

def shift (R : K[X]) := R.comp (X+C 1)

theorem moved (h : Contact R B u) : X^7 ∣ shift R^2-shift B := by
  obtain ⟨T,he⟩ := h.right
  refine ⟨shift T,?_⟩
  unfold shift
  rw [← pow_comp,← sub_comp,he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
    add_sub_cancel_right]

theorem shifted {n : ℕ} (hd : R.natDegree = n) (i : ℕ) :
    (shift R).coeff i =
      ∑ j ∈ Finset.range (n+1), R.coeff j*((j.choose i : ℕ):K) := by
  unfold shift
  conv_lhs => arg 1;arg 1;rw [R.as_sum_range_C_mul_X_pow,hd]
  rw [sum_comp,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,coeff_X_add_C_pow]
  simp

theorem basic (h : Contact R B u) : R.coeff 0 = 1 ∧ (shift R).coeff 0 = u := by
  simp [shift,coeff_zero_eq_eval_zero,eval_comp,h.one,h.zero]

theorem cubic_data (h : Contact R B u) (hx : x = R.coeff 1) (hy : y = (shift R).coeff 1) :
    Form.eval x y u quadratic = B.coeff 2 ∧ Form.eval x y u cubic = B.coeff 3 ∧
    Form.eval x y u (quadratic+3*cubic) = (shift B).coeff 2 ∧
    Form.eval x y u cubic = (shift B).coeff 3 := by
  obtain ⟨h₀,h₁⟩ := low h.left
  obtain ⟨k₀,k₁⟩ := low (moved h)
  obtain ⟨r₀,s₀⟩ := basic h
  rw [r₀] at h₀ h₁
  rw [s₀,shifted h.db] at k₀ k₁
  rw [shifted h.db,shifted h.db]
  have h3 : Form.eval x y u 3 = 3 := by rw [Form.eval_ofNat];norm_num
  have h4 : Form.eval x y u 4 = 4 := by rw [Form.eval_ofNat];norm_num
  simp only [quadratic,cubic,Form.eval_plus,Form.eval_sub,Form.eval_prod,Form.eval_fst,
    Form.eval_snd,Form.eval_third,Form.eval_power,one_value,two_value,h3,h4]
  rw [hx,hy]
  norm_num [Finset.sum_range_succ,Nat.choose] at k₀ k₁ ⊢
  grind

theorem jets (h : Contact R B u) (hx : x = R.coeff 1) (hy : y = (shift R).coeff 1) :
    (∀ i ≤ 6, Form.eval x y u (left i) = 32*u^5*R.coeff i) ∧
    (∀ i ≤ 6, Form.eval x y u (right i) = 32*u^5*(shift R).coeff i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_data h hx hy
  obtain ⟨hr,hs⟩ := basic h
  constructor
  · intro i hi
    rw [left,Form.eval_prod,Form.eval_power,Form.eval_third,
      scaled_eq (a := 1) (t := .fst) h.left h.db (by rw [one_value,hr]) hx h₁ h₂ i hi,hr]
    ring
  intro i hi
  have hd : (shift B).natDegree = 3 := by rw [shift,natDegree_comp,natDegree_X_add_C,h.db]
  rw [right,scaled_eq (a := .third) (t := .snd) (moved h) hd (by rw [Form.eval_third,hs]) hy h₃ h₄ i hi,hs]
  ring

end J2.ThreeEightyFour.Twelve.Jet
