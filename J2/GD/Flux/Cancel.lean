module

public import J2.GD.Flux.Extract
public import J2.GD.Orders

/-! # Removing the apparent poles in the first primitive -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {E r t : ℕ}
  {W f p : Polynomial K} {z J : K}

/-- Each root of f may lose at most one power on moving to the next row. -/
def FirstOrder (f p : Polynomial K) (r : ℕ) : Prop :=
  ∀ z : K, (X-C z)^(r*f.rootMultiplicity z) ∣ (X-C z)*p

theorem primitive_order (hf : f ≠ 0) (hw : W ≠ 0) (he : 0 < E)
    (hp : FirstOrder f p r)
    (h : E*f^r*((E:Polynomial K)*f*derivative W - (↑(t*E+r:ℕ):Polynomial K)*derivative f*W) =
      ((E:Polynomial K)-1)*C J*f^(t+1)*p) (z : K) :
    t*f.rootMultiplicity z ≤ W.rootMultiplicity z := by
  obtain ⟨F,hF,hF'⟩ := order_factor hf z
  obtain ⟨G,hG,hG'⟩ := order_factor hw z
  obtain ⟨T,hT⟩ := hp z
  let m := f.rootMultiplicity z
  let n := W.rootMultiplicity z
  let L := X-C z
  let U := (E:Polynomial K)*F^r*(E*F*(n*G+L*derivative G) -
    (↑(t*E+r:ℕ):Polynomial K)*(m*F+L*derivative F)*G)
  let V := ((E:Polynomial K)-1)*C J*F^(t+1)*T
  have h₁ : L*derivative f = L^m*(m*F+L*derivative F) := at_order_derivative hF
  have h₂ : L*derivative W = L^n*(n*G+L*derivative G) := at_order_derivative hG
  change f = L^m*F at hF
  change W = L^n*G at hG
  change L*p = L^(r*m)*T at hT
  have h₃ : L^(m*r+m+n)*U = L^(m*(t+1)+r*m)*V := by
    calc
      _ = E*f^r*((E:Polynomial K)*f*(L*derivative W) -
          (↑(t*E+r:ℕ):Polynomial K)*(L*derivative f)*W) := by
        rw [h₁,h₂,hF,hG,mul_pow,← pow_mul,pow_add,pow_add]
        unfold U
        ring
      _ = ((E:Polynomial K)-1)*C J*f^(t+1)*(L*p) := by linear_combination L*h
      _ = _ := by rw [hT,hF,mul_pow,← pow_mul,pow_add]; unfold V; ring
  change t*m ≤ n
  by_contra! hn
  have hlt : m*r+m+n < m*(t+1)+r*m := by
    rw [mul_add,mul_one,mul_comm m t,mul_comm r m]
    omega
  have hz := eval_eq_zero_of_order_lt h₃ hlt
  have hh : U.eval z = E*(F.eval z)^r*F.eval z*G.eval z*
      (((E*n:ℕ):K)-(((t*E+r)*m:ℕ):K)) := by
    simp [U,L]
    ring
  have hd : E*n < (t*E+r)*m := by
    rw [add_mul,mul_comm t E,mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hn he).trans_le (Nat.le_add_right _ _)
  rw [hh] at hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr he.ne')
    (pow_ne_zero r hF')) hF') hG') (sub_ne_zero.mpr (by exact_mod_cast hd.ne)) hz

theorem primitive_clear [IsAlgClosed K] (hf : f ≠ 0) (he : 0 < E) (hr : 0 < r)
    (hp : FirstOrder f p r)
    (h : E*f^r*((E:Polynomial K)*f*derivative W - (↑(t*E+r:ℕ):Polynomial K)*derivative f*W) =
      ((E:Polynomial K)-1)*C J*f^(t+1)*p) :
    ∃ U : Polynomial K, E*f^(r-1)*((E:Polynomial K)*f*derivative U-r*derivative f*U) =
      ((E:Polynomial K)-1)*C J*p := by
  have hd : f^t ∣ W := by
    by_cases hw : W = 0
    · rw [hw]; exact dvd_zero _
    apply dvd_of_orders (pow_ne_zero _ hf)
    intro z
    rw [order_pow hf]
    exact primitive_order hf hw he hp h z
  obtain ⟨U,rfl⟩ := hd
  refine ⟨U,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (t+1) hf)
  rw [derivative_mul,Nat.cast_add,Nat.cast_mul] at h
  have hf' : f^(t+1)*f^(r-1) = f^t*f^r := by
    rw [← pow_add,← pow_add,show t+1+(r-1) = t+r by omega]
  linear_combination h +
    (E:Polynomial K)*(E*f*derivative U-r*derivative f*U)*hf' -
    E^2*f^r*U*scaled_derivative_pow f t

end J2.GD
