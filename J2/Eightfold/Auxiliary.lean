module

public import J2.NinetyNine.EightFourth
public import J2.HundredEight.FourTerminal

/-!
# The auxiliary equation for one eightfold root and four simple roots

Normalize the two constant terms to one. A quartic square modulo X⁴
forces a relation among its first three coefficients. With a linear
factor the two last coefficients are already prescribed. Neither
shape can occur in the auxiliary differential equation.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {a b c d u v w j : K} {P Q : Polynomial K}

def Shapes (a b c d : K) : Prop :=
  8*c = 4*a*b-a^3 ∨ (c = 2*a*b ∧ d = a^2*b)

set_option maxHeartbeats 850000 in
theorem aux_scalar (hd : d ≠ 0) (hs : Shapes a b c d)
    (e1 : 12*a+10*u = 0)
    (e2 : 9*a*u+11*b+7*v = 0)
    (e3 : 6*a*v+8*b*u+10*c+4*w = 0)
    (e4 : 3*a*w+5*b*v+7*c*u+9*d = 0)
    (e5 : 2*b*w+4*c*v+6*d*u = 0)
    (e6 : c*w+3*d*v = 0) : False := by
  have hu : u = -6*a/5 := by linear_combination (1/10)*e1
  rw [hu] at e2 e3 e4 e5
  have hv : v = 54*a^2/35-11*b/7 := by linear_combination (1/7)*e2
  rw [hv] at e3 e4 e5 e6
  have hw : w = -81*a^3/35+333*a*b/70-5*c/2 := by linear_combination (1/4)*e3
  rw [hw] at e4 e5 e6
  rcases hs with h|⟨hc,hd'⟩
  · have hc : c = a*b/2-a^3/8 := by linear_combination (1/8)*h
    rw [hc] at e4 e5 e6
    have hd' : d = 185*a^4/336-131*a^2*b/84+55*b^2/63 := by linear_combination (1/9)*e4
    rw [hd'] at e5 e6
    -- A Bézout identity for the remaining quadratic and cubic in b.
    have ha : a = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 9)
      apply mul_left_cancel₀ (show (698806513335:K) ≠ 0 by norm_num)
      linear_combination
        -560/13*(469845030681*a^4-887709177540*a^2*b+326490428000*b^2)*e5
        -94080*a*(361371889*a^2-87693710*b)*e6
    rw [ha] at e6
    have hb : b = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      linear_combination -94080/387200*e6
    exact hd (by rw [hd',ha,hb]; norm_num)
  · rw [hc,hd'] at e6
    have hz : d*b = 0 := by rw [hd']; linear_combination -5/26*e6
    exact hd (by rw [hd',(mul_eq_zero.mp hz).resolve_left hd,mul_zero])

theorem aux_normal (hp : P.natDegree = 4) (hq : Q.natDegree = 3)
    (hp₀ : P.coeff 0 = 1) (hq₀ : Q.coeff 0 = 1)
    (he : C j = -3*aux P Q)
    (hs : Shapes (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)) : False := by
  have hd : P.coeff 4 ≠ 0 := by
    rw [← hp,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hp; contradiction
  have hp' (i : ℕ) (hi : 4 < i) : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq' (i : ℕ) (hi : 3 < i) : Q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h (i : ℕ) (hi : i ≠ 0) : (aux P Q).coeff i = 0 := by
    have hc := congrArg (fun p : Polynomial K => p.coeff i) he
    rw [coeff_C,ite_eq_right hi,neg_mul,coeff_neg,coeff_ofNat_mul,eq_comm,neg_eq_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by norm_num)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  norm_num [aux,coeff_add,coeff_product,coeff_eulerOp,Finset.sum_range_succ,hp₀,hq₀]
    at e1 e2 e3 e4 e5 e6
  simp (disch := decide) only [hp',hq',mul_zero,zero_mul,add_zero,zero_add] at e4 e5 e6
  apply aux_scalar (u := Q.coeff 1) (v := Q.coeff 2) (w := Q.coeff 3) hd hs
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination e4
  · linear_combination e5
  · linear_combination e6

omit [CharZero K] in
theorem aux_scale (P Q : Polynomial K) (a b : K) :
    aux (C a*P) (C b*Q) = C (a*b)*aux P Q := by
  rw [aux,aux,eulerOp,eulerOp,eulerOp,eulerOp,derivative_C_mul,derivative_C_mul,map_mul]
  ring

theorem aux_impossible (hp : P.natDegree = 4) (hq : Q.natDegree = 3)
    (he : C j = -3*aux P Q) (hj : j ≠ 0)
    (hs : ∀ R : Polynomial K, ∀ c : K, R = C c*P → R.coeff 0 = 1 →
      Shapes (R.coeff 1) (R.coeff 2) (R.coeff 3) (R.coeff 4)) : False := by
  have h₀ := congrArg (eval 0) he
  norm_num [aux,eulerOp,eval_ofNat] at h₀
  have hp₀ : P.eval 0 ≠ 0 := fun hz => hj (by simpa [hz] using h₀)
  have hq₀ : Q.eval 0 ≠ 0 := fun hz => hj (by simpa [hz] using h₀)
  let a := (P.eval 0)⁻¹
  let b := (Q.eval 0)⁻¹
  have ha : (C a*P).coeff 0 = 1 := by
    rw [coeff_C_mul,coeff_zero_eq_eval_zero,inv_mul_cancel₀ hp₀]
  have hb : (C b*Q).coeff 0 = 1 := by
    rw [coeff_C_mul,coeff_zero_eq_eval_zero,inv_mul_cancel₀ hq₀]
  refine aux_normal (j := a*b*j) (by rw [natDegree_C_mul (inv_ne_zero hp₀),hp])
    (by rw [natDegree_C_mul (inv_ne_zero hq₀),hq]) ha hb ?_ (hs _ a rfl ha)
  rw [map_mul,he,aux_scale]
  ring

end J2.Eightfold
