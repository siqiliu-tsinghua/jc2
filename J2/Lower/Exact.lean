module

public import J2.Univariate.Orders

/-!
# Obstruction to an exact logarithmic differential

A nonzero root of f contributes a nonzero residue to X f'/f. To read
the contribution without Laurent series, strip off the powers of X-z
from the three polynomials in the two cross-multiplied identities.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {z : K} {m n : ℕ} {f g t u v : Polynomial K}

theorem at_order_derivative (h : f = (X-C z)^m*g) :
    (X-C z)*derivative f = (X-C z)^m*((m : Polynomial K)*g+(X-C z)*derivative g) := by
  rw [h,derivative_mul,mul_add,← mul_assoc,scaled_derivative_pow,derivative_X_sub_C]
  ring

theorem eval_eq_zero_of_order_lt (h : (X-C z)^m*u = (X-C z)^n*v)
    (hlt : m < n) : u.eval z = 0 := by
  have he : u = (X-C z)^(n-m)*v := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero z))
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le,h]
  rw [he,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by omega),zero_mul]

variable [CharZero K] {a b : ℤ}

theorem not_exact (ha : 0 < a) (hf : f ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0)
    (hz : z ≠ 0) (hm : 0 < f.rootMultiplicity z)
    (hr : RowRel a b f t)
    (he : (a:Polynomial K)*f*derivative g - (b:Polynomial K)*g*derivative f =
      -(t*X*derivative f)) : False := by
  have hd := hm.trans_le (order_le_degree f z)
  have hrel := hr.orders ha hf ht hd z
  obtain ⟨F,hF,hF'⟩ := order_factor hf z
  obtain ⟨G,hG,hG'⟩ := order_factor hg z
  obtain ⟨T,hT,hT'⟩ := order_factor ht z
  let m := f.rootMultiplicity z
  let n := g.rootMultiplicity z
  let l := t.rootMultiplicity z
  let L := X-C z
  let D := (m:Polynomial K)*F+L*derivative F
  let E := (n:Polynomial K)*G+L*derivative G
  let U := (a:Polynomial K)*F*E - (b:Polynomial K)*G*D
  let V := -(T*X*D)
  have hdF : L*derivative f = L^m*D := at_order_derivative hF
  have hdG : L*derivative g = L^n*E := at_order_derivative hG
  change f = L^m*F at hF
  change g = L^n*G at hG
  change t = L^l*T at hT
  have hpow : L^n*U = L^l*V := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero z))
    change L^m*(L^n*U) = L^m*(L^l*V)
    calc
      _ = (a:Polynomial K)*f*(L*derivative g) - (b:Polynomial K)*g*(L*derivative f) := by
        rw [hdG,hdF,hF,hG]
        unfold U
        ring
      _ = -(t*X*(L*derivative f)) := by linear_combination L*he
      _ = _ := by rw [hdF,hT]; unfold V; ring
  have hv : V.eval z ≠ 0 := by
    have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [V,D,L,hT',hz,hn,hF']
  have hu : U.eval z = ((a*(n:ℤ)-b*(m:ℤ):ℤ):K)*F.eval z*G.eval z := by
    simp [U,E,D,L]
    ring
  have hl : a*(l:ℤ) = b*(m:ℤ) := hrel
  rw [← hl] at hu
  rcases lt_trichotomy n l with h|h|h
  · have hne : a*(n:ℤ)-a*(l:ℤ) ≠ 0 :=
      sub_ne_zero.mpr (mul_lt_mul_of_pos_left (by omega) ha).ne
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hne) hF') hG'
      (hu.symm.trans (eval_eq_zero_of_order_lt hpow h))
  · rw [h] at hpow hu
    have huv := mul_left_cancel₀ (pow_ne_zero l (X_sub_C_ne_zero z)) hpow
    exact hv (by rw [← huv,hu,sub_self,Int.cast_zero,zero_mul,zero_mul])
  · exact hv (eval_eq_zero_of_order_lt hpow.symm h)

end J2
