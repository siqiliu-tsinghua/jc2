module

public import J2.ThreeEights.Fifth
public import J2.Poles.Three

/-! # The first six equations of the clock for three octuple centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeEights
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Poles

def base (a b : K) := X*(X-C a)*(X-C b)

theorem base_degree (a b : K) : (base a b).natDegree = 3 := by
  rw [base,(monic_X.mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
    monic_X.natDegree_mul (monic_X_sub_C a)]
  simp

theorem reduce (h : Clock 4 12 (base a b^8) (base a b*g) 1) :
    20*g*derivative (base a b)-12*base a b*derivative g = 1 := by
  have he := h.eqn
  norm_num only [derivative_pow,derivative_mul,Nat.cast_ofNat,map_one,map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  linear_combination he

variable [CharZero K]

theorem top {s p : K} (hn : g.natDegree = 5)
    (h : g*60*X^2-g*C (40*s)*X^1+g*C (20*p)-
      derivative g*12*X^3+derivative g*C (12*s)*X^2-derivative g*C (12*p)*X^1 = 1) :
    81*p^3-162*p^2*s^2+63*p*s^4-7*s^6 = 0 := by
  have hn' : g.coeff 5 ≠ 0 := by
    rw [← hn,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hn)
  have hz : g.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 := congrArg (fun f : K[X] => f.coeff 1) h
  have h2 := congrArg (fun f : K[X] => f.coeff 2) h
  have h3 := congrArg (fun f : K[X] => f.coeff 3) h
  have h4 := congrArg (fun f : K[X] => f.coeff 4) h
  have h5 := congrArg (fun f : K[X] => f.coeff 5) h
  have h6 := congrArg (fun f : K[X] => f.coeff 6) h
  norm_num [-map_mul,coeff_mul_X_pow',coeff_mul_C,coeff_derivative,coeff_ofNat_mul,coeff_mul_ofNat,
    coeff_one,hz] at h1 h2 h3 h4 h5 h6
  apply mul_right_cancel₀ hn'
  linear_combination (729*h1+486*s*h2+(-243*p+567*s^2)*h3/2+
    126*s^3*h4+(-81*p^2+189*p*s^2+21*s^4)*h5+(54*p^2*s+168*p*s^3-14*s^5)*h6)/40


theorem position (h : Clock 4 12 (base a b^8) g 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : locus (b/(a-b)) = 0 := by
  have hr (z : K) (hh : (base a b ^ 8).IsRoot z) : 1 ≤ g.rootMultiplicity z :=
    (rootMultiplicity_pos h.nonzero).mpr (h.at_root hh).1
  obtain ⟨T,ht⟩ := three_dvd h.nonzero ha hb hab
    (hr 0 (by simp [IsRoot,base])) (hr a (by simp [IsRoot,base])) (hr b (by simp [IsRoot,base]))
  simp only [pow_one] at ht
  change g = base a b*T at ht
  subst g
  have hg : (base a b*T).natDegree = 3+T.natDegree := by
    rw [natDegree_mul (left_ne_zero_of_mul h.nonzero) (right_ne_zero_of_mul h.nonzero),
      base_degree]
  have hd : (base a b^8).natDegree = 24 := by rw [natDegree_pow,base_degree]
  have he := h.degree (by omega) (by omega)
  have hq := reduce h
  have hv : 81*(a*b)^3-162*(a*b)^2*(a+b)^2+63*(a*b)*(a+b)^4-7*(a+b)^6 = 0 := by
    apply top (g := T) (by omega)
    simp only [base,derivative_mul,derivative_X,derivative_C,map_sub,map_add,map_mul,
      map_ofNat] at hq ⊢
    linear_combination hq
  have hn := sub_ne_zero.mpr hab
  unfold locus
  field_simp
  linear_combination -hv

end J2.ThreeEights
