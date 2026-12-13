module

public import J2.Good.Balance

/-! # Euler equations at indices divisible by the residue characteristic -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

theorem euler_coeff (f : Polynomial R) (i : ℕ) :
    (X*derivative f).coeff i = i*f.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- Cancel p on the selected coefficients before passing to the special fiber. -/
theorem contract_euler [IsDomain R] [CharZero R] (φ : R →+* S) (hp : p ≠ 0)
    {f g : Polynomial R} (he : X*derivative f = (p:Polynomial R)*g) :
    X*derivative (contract p (f.map φ)) = contract p (g.map φ) := by
  ext i
  rw [euler_coeff,coeff_contract hp,coeff_contract hp,coeff_map,coeff_map,← map_natCast φ,
    ← map_mul]
  apply congrArg φ
  have hh := congrArg (fun u : Polynomial R => u.coeff (i*p)) he
  simp only [euler_coeff,coeff_natCast_mul,Nat.cast_mul] at hh
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := R) |>.mpr hp)
  linear_combination hh

theorem contract_power_euler [IsDomain R] [CharZero R] (φ : R →+* S)
    (hp : p ≠ 0) (g : Polynomial R) :
    X*derivative (contract p ((g.map φ)^p)) =
      contract p (X*derivative (g.map φ)*(g.map φ)^(p-1)) := by
  have he : X*derivative (g^p) = (p:Polynomial R)*(X*derivative g*g^(p-1)) := by
    rw [derivative_pow,C_eq_natCast]
    ring
  simpa only [Polynomial.map_pow,Polynomial.map_mul,map_X,derivative_map]
    using contract_euler φ hp he

section
variable [ExpChar R p]

theorem contract_power (hp : p ≠ 0) (f : Polynomial R) :
    contract p (f^p) = f.map (frobenius R p) := by
  rw [← map_frobenius_expand, map_expand,contract_expand p hp]

theorem contract_mul_power (hp : p ≠ 0) (f g : Polynomial R) :
    contract p (f*g^p) = contract p f * g.map (frobenius R p) := by
  rw [← map_frobenius_expand,map_expand,contract_mul_expand hp]

end

theorem Balance.contract_eq [IsDomain R] [CharZero R] (φ : R →+* S)
    {m n v : ℕ} (hp : p = n+(v+1)) {f g l : Polynomial R} (h : Balance m n p f g l) :
    contract p ((f.map φ)^(m-1)*(g.map φ)^v) +
      contract p (X*derivative (g.map φ)*l.map φ*(g.map φ)^v) =
      contract p (l.map φ*(g.map φ)^(v+1)) +
        X*derivative (contract p (l.map φ*(g.map φ)^(v+1))) := by
  have hn : p ≠ 0 := by omega
  have he : X*derivative (l*g^(v+1)) =
      (p:Polynomial R)*(f^(m-1)*g^v+X*derivative g*l*g^v-l*g^(v+1)) := by
    have ht := h.second
    rw [bracket,Nat.cast_one] at ht
    rw [derivative_mul,derivative_pow,C_eq_natCast,Nat.add_sub_cancel,pow_succ]
    have ha : (p:Polynomial R) = n + ((↑(v+1:ℕ)):Polynomial R) := by rw [hp,Nat.cast_add]
    rw [ha] at ht ⊢
    linear_combination g^v*ht
  have hx := contract_euler φ hn he
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    map_X] at hx
  rw [derivative_map,hx,← contract_add hn,← contract_add hn,add_sub_cancel]

/-- A linear denominator in the reduction of the auxiliary quotient. -/
theorem linear_contract {K : Type*} [Field K] [ExpChar K p] {n v : ℕ}
    (hp : p = n+(v+1)) (f g l : Polynomial K) (t : K)
    (hc : contract p f + contract p (X*derivative g*l*g^v) =
      contract p (l*g^(v+1)) + X*derivative (contract p (l*g^(v+1))))
    (hd : X*derivative (contract p (g^p)) = contract p (X*derivative g*g^(p-1)))
    (ht : l*(linear t)^p = g^n) :
    contract p f * ((linear t).map (frobenius K p))^2 = g.map (frobenius K p) := by
  have hn : p ≠ 0 := by omega
  let W := (linear t).map (frobenius K p)
  let Z := contract p (l*g^(v+1))
  have hw : W-X*derivative W = 1 := by simp [W,linear]
  have hz : Z*W = g.map (frobenius K p) := by
    unfold Z W
    rw [← contract_mul_power hn,show l*g^(v+1)*linear t^p = g^p by
      rw [mul_right_comm,ht,← pow_add,← hp],contract_power hn]
  have hb : contract p (X*derivative g*l*g^v)*W = X*derivative (Z*W) := by
    rw [hz,← contract_power hn,hd]
    unfold W
    rw [← contract_mul_power hn]
    congr 1
    rw [mul_right_comm,mul_assoc _ l,ht,mul_assoc,← pow_add,show n+v = p-1 by omega]
  rw [derivative_mul] at hb
  rw [← hz]
  change contract p f * W^2 = Z*W
  change contract p f + _ = Z+X*derivative Z at hc
  linear_combination W^2*hc-W*hb+Z*W*hw

theorem Balance.linear_contract [IsDomain R] [CharZero R] {K : Type*} [Field K]
    [ExpChar K p] (φ : R →+* K) {m n v : ℕ} (hp : p = n+(v+1))
    {f g l : Polynomial R} (h : Balance m n p f g l) (t : K)
    (ht : l.map φ*(linear t)^p = (g.map φ)^n) :
    contract p ((f.map φ)^(m-1)*(g.map φ)^v) * ((linear t).map (frobenius K p))^2 =
      (g.map φ).map (frobenius K p) := by
  exact Good.linear_contract hp _ _ _ t (h.contract_eq φ hp)
    (contract_power_euler φ (by omega) g) ht

end J2.Good
