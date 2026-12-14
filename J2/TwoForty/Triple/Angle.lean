module

public import J2.TwoForty.Triple.Normalize
public import J2.TwoRoots.Bracket

/-! # The two possible leading polynomials at the threefold angle -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {E F : Plane K} {A B : Polynomial K} {J a b : K} {n m : ℕ}

def term (n : ℕ) (a : K) := C a*X^n

theorem term_coeff (n : ℕ) (a : K) (i : ℕ) :
    (term n a).coeff i = if i = n then a else 0 := by
  rw [term,coeff_C_mul_X_pow]

theorem term_mul (m n : ℕ) (a b : K) : term m a * term n b = term (m+n) (a*b) := by
  rw [term,term,term,mul_mul_mul_comm,← map_mul,← pow_add]

theorem term_deriv (n : ℕ) (a : K) :
    derivative (term n a) = term (n-1) (a*n) := by
  rw [term,term,derivative_C_mul,derivative_X_pow,map_mul,map_natCast]
  ring

theorem term_deg (n : ℕ) (a : K) : (term n a).natDegree ≤ n :=
  (natDegree_C_mul_le ..).trans_eq (natDegree_X_pow n)

theorem term_scale (a b : K) (n : ℕ) : C a*term n b = term n (a*b) := by
  rw [term,term,map_mul,mul_assoc]

def leadE (a b : K) := term 9 (1:K)+term 5 (3*a)+term 1 (3*(a^2+b))

def preF (p q r : K) := term 12 (1:K)+term 8 p+term 4 q+term 0 r

def leadF (a b : K) := preF (4*a) (6*a^2+4*b) (8*a^3/3+4*a*b)

def trial (A B : Polynomial K) := C 3*(A*derivative B)-C 4*(derivative A*B)

theorem Physical.first_shape [CharZero K] (h : Physical E F 1 J) :
    ∃ a b, border E = leadE a b := by
  let a := (border E).coeff 5/3
  let b := (border E).coeff 1/3-a^2
  refine ⟨a,b,?_⟩
  have ht : (border E).coeff 9 = 1 := h.form.leadA.trans (one_pow _)
  ext i
  simp only [leadE,coeff_add,term_coeff]
  by_cases hv : i = 9
  · simp [hv,ht]
  by_cases hu : i = 5
  · simp [hu,a];ring
  by_cases hw : i = 1
  · simp [hw,b];ring
  simp only [ite_eq_right hv,ite_eq_right hu,ite_eq_right hw,add_zero]
  by_cases hl : 9 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.form.da.trans_lt hl)
  rw [← coeffX_zero]
  exact four_entry h.ge (by omega)

theorem Physical.second_shape (h : Physical E F 1 J) :
    ∃ p q r, border F = preF p q r := by
  refine ⟨(border F).coeff 8,(border F).coeff 4,(border F).coeff 0,?_⟩
  have ht : (border F).coeff 12 = 1 := h.form.leadB.trans (one_pow _)
  ext i
  simp only [preF,coeff_add,term_coeff]
  by_cases hv : i = 12
  · simp [hv,ht]
  by_cases hu : i = 8
  · simp [hu]
  by_cases hw : i = 4
  · simp [hw]
  by_cases hz : i = 0
  · simp [hz]
  simp only [ite_eq_right hv,ite_eq_right hu,ite_eq_right hw,ite_eq_right hz,add_zero]
  by_cases hl : 12 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.form.db.trans_lt hl)
  rw [← coeffX_zero]
  exact four_entry h.gf (by omega)

structure Laws (a b : K) : Prop where
  weight : a^4 = 6*b^2
  nz : a ≠ 0
  k : a^2+b ≠ 0
  l : 2*a^2+3*b ≠ 0

variable [CharZero K]

set_option maxHeartbeats 800000 in
theorem main_coefficients {p q r : K}
    (h : trial (leadE a b) (preF p q r) = C J) (hj : J ≠ 0) :
    Laws a b ∧ preF p q r = leadF a b := by
  have h₁ := congrArg (fun f : Polynomial K => f.coeff 16) h
  have h₂ := congrArg (fun f : Polynomial K => f.coeff 12) h
  have h₃ := congrArg (fun f : Polynomial K => f.coeff 8) h
  have h₄ := congrArg (fun f : Polynomial K => f.coeff 4) h
  have h₀ := congrArg (fun f : Polynomial K => f.coeff 0) h
  norm_num [trial,leadE,preF,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff,coeff_C] at h₀ h₁ h₂ h₃ h₄
  have hp : p = 4*a := by linear_combination -h₁/12
  subst p
  have hq : q = 6*a^2+4*b := by linear_combination -h₂/24
  subst q
  have hr : r = 8*a^3/3+4*a*b := by linear_combination -h₃/36
  subst r
  have he : -16*a*(a^2+b)*(2*a^2+3*b) = J := by linear_combination h₀
  have hn := he.trans_ne hj
  exact ⟨⟨by linear_combination -h₄/16,
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn)),
    right_ne_zero_of_mul (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩,rfl⟩

theorem Physical.angle (h : Physical E F 1 J) :
    ∃ a b, Laws a b ∧ border E = leadE a b ∧ border F = leadF a b := by
  obtain ⟨a,b,he⟩ := h.first_shape
  obtain ⟨p,q,r,hf⟩ := h.second_shape
  have ht : trial (leadE a b) (preF p q r) = C J := by
    rw [← he,← hf,trial,map_ofNat,map_ofNat,← mul_assoc,← mul_assoc]
    exact h.form.eqn
  obtain ⟨w,hw⟩ := main_coefficients ht h.jn
  exact ⟨a,b,w,he,hf.trans hw⟩

omit [CharZero K] in
theorem Laws.shift (h : Laws a b) {v : K} (hv : v^2 ≠ 6) : a^2+v*b ≠ 0 := by
  intro he
  have he' : v^2*a^4 = 6*a^4 := by
    linear_combination v^2*h.weight+6*(v*b-a^2)*he
  exact hv (mul_right_cancel₀ (pow_ne_zero _ h.nz) he')

end J2.TwoForty.First
