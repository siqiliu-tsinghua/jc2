module

public import J2.Poles.Angle

/-! # The six coefficients of a threefold rotation at a terminal eightfold root -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Angle
open Polynomial

variable {K : Type*} [Field K] {A B R : Polynomial K} {u L a b t d e v : K}

/-- The first two coefficients of the square root and the first three corrections. -/
def form (u a b t d e : K) : Polynomial K :=
  C (u^2)*X^16 + C (u^2*(2*a))*X^13 + C (u^2*(a^2+2*b))*X^10 +
    C (u^2*(2*a*b+2*t))*X^7 + C (u^2*(b^2+2*a*t+2*d))*X^4 + C (u^2*(2*b*t+2*e))*X^1

theorem representation [CharZero K] (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) :
    ∃ a b t d e, A = form u a b t d e := by
  have hs (z w : K) : ∃ k : K, z = u^2*(w+2*k) := by
    refine ⟨(z/u^2-w)/2,?_⟩
    field_simp
    ring
  obtain ⟨a,ha⟩ := hs (A.coeff 13) 0
  rw [zero_add] at ha
  obtain ⟨b,hb⟩ := hs (A.coeff 10) (a^2)
  obtain ⟨t,ht⟩ := hs (A.coeff 7) (2*a*b)
  obtain ⟨d,hd⟩ := hs (A.coeff 4) (b^2+2*a*t)
  obtain ⟨e,he⟩ := hs (A.coeff 1) (2*b*t)
  refine ⟨a,b,t,d,e,?_⟩
  ext j
  rw [form]
  simp only [coeff_add,coeff_C_mul_X_pow]
  have hl : A.coeff 16 = u^2 := h.leadA
  by_cases hj : j = 16 ∨ j = 13 ∨ j = 10 ∨ j = 7 ∨ j = 4 ∨ j = 1
  · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [hl,ha,hb,ht,hd,he]
  simp (disch := omega) only [ite_eq_right,zero_add]
  rcases le_or_gt j 16 with h₁|h₁
  · exact h.first j h₁ (by omega)
  exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt h₁)

def bracket (A B : Polynomial K) := X*(2*A*derivative B-3*derivative A*B)

theorem bracket_add (P Q B : Polynomial K) :
    bracket (P+Q) B = bracket P B+bracket Q B := by
  simp only [bracket,map_add]
  ring

def part (B : Polynomial K) (j n : ℕ) : K :=
  if j ≤ n then (2*↑(n-j:ℕ)-3*(j:K))*B.coeff (n-j) else 0

theorem bracket_single (z : K) (B : Polynomial K) (j n : ℕ) :
    (bracket (C z*X^j) B).coeff n = z*part B j n := by
  have he : bracket (C z*X^j) B =
      C z*(X^j*(2*(X*derivative B)-C (3*(j:K))*B)) := by
    rw [bracket,derivative_mul,derivative_C,map_mul,map_ofNat,C_eq_natCast]
    have h := scaled_derivative_pow (X : Polynomial K) j
    rw [derivative_X] at h
    linear_combination -3*C z*B*h
  have hh (i : ℕ) : (X*derivative B).coeff i = i*B.coeff i := by
    cases i with
    | zero => simp
    | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
  rw [he,coeff_C_mul,coeff_X_pow_mul',part]
  split
  · rw [coeff_sub,coeff_ofNat_mul,hh,coeff_C_mul]; ring
  rfl

theorem row (h : EndForm 2 3 8 3 A B u L) (ha : A = form u a b t d e) (n : ℕ) :
    u^2*part B 16 n + u^2*(2*a)*part B 13 n + u^2*(a^2+2*b)*part B 10 n +
    u^2*(2*a*b+2*t)*part B 7 n + u^2*(b^2+2*a*t+2*d)*part B 4 n +
    u^2*(2*b*t+2*e)*part B 1 n = if n = 1 then L else 0 := by
  have hh : bracket A B = C L*X^1 := by
    rw [bracket,pow_one,mul_comm (C L)]
    exact congrArg (fun p : Polynomial K => X*p) (by simpa using h.eqn)
  rw [ha,form] at hh
  simpa only [bracket_add,coeff_add,bracket_single,coeff_C_mul_X_pow] using
    congrArg (fun p : Polynomial K => p.coeff n) hh

structure System (a b t d e u L : K) : Prop where
  nine : 3*a*d^2-6*d*e+t^3 = 0
  ten : a^2*d^2-2*a*d*e+a*t^3+2*b*d^2+2*d*t^2-2*e^2 = 0
  eleven : 2*a^2*t^3+7*a*b*d^2+6*a*d*t^2-6*a*e^2-2*b*d*e+4*b*t^3+11*d^2*t+11*e*t^2 = 0
  twelve : 3*a*b*t^3+4*a*d^2*t+7*a*e*t^2+2*b^2*d^2+2*b*d*t^2-2*b*e^2+4*d^3+6*d*e*t = 0
  last : L = -9*u^5*(b*t+e)*(b*t^2+d^2+2*e*t)

variable [CharZero K]

set_option maxHeartbeats 1200000 in
theorem compute (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (ha : A = form u a b t d e) :
    B.coeff 21 = u^3*(3*a) ∧ B.coeff 18 = u^3*(3*(a^2+b)) ∧
    B.coeff 15 = u^3*(a^3+6*a*b+3*t) ∧ System a b t d e u L := by
  have hg (j : ℕ) (hj : 24 < j) : B.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj)
  have g0 : B.coeff 24 = u^3 := h.leadB
  have g1 : B.coeff 21 = u^3*(3*a) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 37
    norm_num [part,g0,hg] at eq
    linear_combination -eq/6
  have g2 : B.coeff 18 = u^3*(3*(a^2+b)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 34
    norm_num [part,g1,g0,hg] at eq
    linear_combination -eq/12
  have g3 : B.coeff 15 = u^3*(a^3+6*a*b+3*t) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 31
    norm_num [part,g2,g1,g0,hg] at eq
    linear_combination -eq/18
  have g4 : B.coeff 12 = u^3*(3*(a^2*b+2*a*t+b^2+d)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 28
    norm_num [part,g3,g2,g1,g0,hg] at eq
    linear_combination -eq/24
  have g5 : B.coeff 9 = u^3*(3*(a^2*t+a*b^2+a*d+2*b*t+e)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 25
    norm_num [part,g4,g3,g2,g1,g0] at eq
    linear_combination -eq/30
  have g6 : B.coeff 6 = u^3*((12*a*b*t+6*a*e+2*b^3+6*b*d+3*t^2)/2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 22
    norm_num [part,g5,g4,g3,g2,g1] at eq
    linear_combination -eq/36
  have g7 : B.coeff 3 = u^3*(3*(a*t^2+2*b^2*t+2*b*e+2*d*t)/2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 19
    norm_num [part,g6,g5,g4,g3,g2] at eq
    linear_combination -eq/42
  have g8 : B.coeff 0 = u^3*(3*(b*t^2+d^2+2*e*t)/2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    have eq := row h ha 16
    norm_num [part,g7,g6,g5,g4,g3] at eq
    linear_combination -eq/48
  refine ⟨g1,g2,g3,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    have eq := row h ha 13
    norm_num [part,g8,g7,g6,g5,g4] at eq
    linear_combination -eq/27
  · apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    have eq := row h ha 10
    norm_num [part,g8,g7,g6,g5] at eq
    linear_combination -eq/45
  · apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    have eq := row h ha 7
    norm_num [part,g8,g7,g6] at eq
    linear_combination -eq/9
  · apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    have eq := row h ha 4
    norm_num [part,g8,g7] at eq
    linear_combination -eq/9
  · have eq := row h ha 1
    norm_num [part,g8] at eq
    linear_combination -eq

theorem value (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (ha : A = form u a b t d e)
    (hd : R.degree < 16) (hv : R.coeff 15 = v*A.coeff 16) (hh : A ∣ B-R) :
    v = u*t ∧ System a b t d e u L := by
  obtain ⟨g1,g2,g3,sys⟩ := compute h hu ha
  refine ⟨?_,sys⟩
  obtain ⟨T,hT⟩ := hh
  have hdeg : T.natDegree ≤ 8 := by
    by_cases ht : T = 0
    · simp [ht]
    have h₁ : A ≠ 0 := by intro hz; have := h.da; simp [hz] at this
    have h₂ := natDegree_sub_le B R
    have h₃ := natDegree_le_iff_degree_le.mpr (show R.degree ≤ ↑(16:ℕ) by exact hd.le)
    rw [hT,natDegree_mul h₁ ht,h.da,h.db] at h₂
    omega
  have ht (j : ℕ) (hj : 8 < j) : T.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hr := (degree_lt_iff_coeff_zero R 16).mp hd
  have hl : A.coeff 16 = u^2 := h.leadA
  have g0 : B.coeff 24 = u^3 := h.leadB
  rw [hl] at hv
  rw [ha,form] at hT
  have h₁ := congrArg (fun p => coeff p 24) hT
  have h₂ := congrArg (fun p => coeff p 21) hT
  have h₃ := congrArg (fun p => coeff p 18) hT
  have h₄ := congrArg (fun p => coeff p 15) hT
  simp only [coeff_sub,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul'] at h₁ h₂ h₃ h₄
  norm_num [ht,hr,hv,g0,g1,g2,g3] at h₁ h₂ h₃ h₄
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  linear_combination -h₄+2*a*h₃-(3*a^2-2*b)*h₂+(4*a^3-6*a*b+2*t)*h₁

end J2.Eightfold.Angle
