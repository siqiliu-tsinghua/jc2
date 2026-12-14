module

public import J2.GD.Flux.LightOrder

/-! # Polynomial clearance with a prescribed pole at zero -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {t E r a D F l : ℕ} {J : K}
  {f W p : K[X]} {P Q : Plane K}

/-- Allow up to a*r additional powers of X in the denominator of a primitive.
Multiplying the leading polynomial by X^(aE) and the primitive numerator by
X^(a(tE+r)) leaves the logarithmic derivative unchanged. -/
theorem pad_flux (a : ℕ)
    (h : E*f^r*((E:K[X])*f*derivative W - (↑(t*E+r:ℕ):K[X])*derivative f*W) =
      ((E:K[X])-1)*C J*f^(t+1)*p) :
    (E:K[X])*(X^(a*E)*f)^r*((E:K[X])*(X^(a*E)*f)*derivative (X^(a*(t*E+r))*W) -
      (↑(t*E+r:ℕ):K[X])*derivative (X^(a*E)*f)*(X^(a*(t*E+r))*W)) =
    ((E:K[X])-1)*C J*(X^(a*E)*f)^(t+1)*(X^(a*E*r+a*r)*p) := by
  let L : K[X] := X^(a*E)
  let N : K[X] := X^(a*(t*E+r))
  have hh : (E:K[X])*L*derivative N = ↑(t*E+r:ℕ)*derivative L*N := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [mul_left_comm X, ← mul_assoc X, mul_left_comm X]
    unfold N L
    rw [scaled_derivative_pow,scaled_derivative_pow,Nat.cast_mul,Nat.cast_mul]
    ring
  have hp : X^(a*E*r+a*r) = L^r * X^(a*r) := by unfold L; rw [pow_add,pow_mul X (a*E)]
  have hn : L^t*X^(a*r) = N := by
    unfold L N
    rw [← pow_mul,← pow_add,show a*E*t+a*r = a*(t*E+r) by ring]
  rw [hp,mul_pow,mul_pow,pow_succ (X^(a*E):K[X]) t,derivative_mul,derivative_mul]
  change (E:K[X])*(L^r*f^r)*((E:K[X])*(L*f)*(derivative N*W+N*derivative W) -
    (↑(t*E+r:ℕ):K[X])*(derivative L*f+L*derivative f)*(N*W)) =
    ((E:K[X])-1)*C J*(L^t*L*f^(t+1))*(L^r*X^(a*r)*p)
  linear_combination L^r*L*N*h + (E:K[X])*L^r*f^r*f*W*hh -
    ((E:K[X])-1)*C J*L*f^(t+1)*L^r*p*hn

variable [CharZero K]

theorem padded_primitive [IsAlgClosed K] (hf : f ≠ 0) (hr : 0 < r) (he : 1 < E)
    (hE : E = r*D) (hl : l+1 = E+F-1)
    (hb : border P = f^r) (hp : FirstOrder (X^(a*E)*f) (X^(a*E*r+a*r)*coeffX P 1) r) (hj : J ≠ 0)
    (hc : localJac E F P Q = MvPolynomial.C J*x K^l) :
    ∃ U : Polynomial K, X^(a*E*r+a*r)*coeffX P 1 = correction r D (X^(a*E)*f) U := by
  obtain ⟨t,S,_,h⟩ := inverseJet (Nat.zero_lt_of_lt he) hb (l+1)
  obtain ⟨W,hw⟩ := h.primitive hf (Nat.lt_succ_self _) hl hc
  obtain ⟨U,hU⟩ := primitive_clear (mul_ne_zero (pow_ne_zero _ X_ne_zero) hf)
    (Nat.zero_lt_of_lt he) hr hp (pad_flux a hw)
  let b := ((E:K)-1)*J
  have hn : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he.ne')) hj
  let α := (E:K)*r/b
  have ha : C b*C α = (E:Polynomial K)*r := by
    rw [← map_mul,show b*α = E*(r:K) by unfold α; field_simp,map_mul,map_natCast,map_natCast]
  have h₁ : C b = ((E:Polynomial K)-1)*C J := by simp [b]
  have h₂ : (E:Polynomial K) = r*(D:Polynomial K) := by exact_mod_cast hE
  refine ⟨C α*U,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [correction,derivative_mul,derivative_C,zero_mul,zero_add]
  rw [← h₁] at hU
  linear_combination -hU -
    (X^(a*E)*f)^(r-1)*((D:Polynomial K)*(X^(a*E)*f)*derivative U-derivative (X^(a*E)*f)*U)*ha +
    (E:Polynomial K)*(X^(a*E)*f)^(r-1)*(X^(a*E)*f)*derivative U*h₂

end J2.GD
