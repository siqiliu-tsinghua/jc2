module

public import J2.Good.Contract

/-! # Contracting a balanced pair when the gap is a multiple of the prime -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {R K : Type*} [CommRing R] [Field K] {m n k v p : ℕ}
    {f g l : Polynomial R}

theorem contract_nat (hp : p ≠ 0) (k : ℕ) (f : Polynomial R) :
    contract p ((k:R[X])*f) = (k:R[X])*contract p f := by
  ext i
  rw [coeff_contract hp,coeff_natCast_mul,coeff_natCast_mul,coeff_contract hp]

theorem Balance.multiple (h : Balance m n (k*p) f g l) (hp : p = n+(v+1)) :
    X*derivative (l*g^(v+1)) =
      (p:Polynomial R)*((k:R[X])*(f^(m-1)*g^v)+X*derivative g*l*g^v-(k:R[X])*(l*g^(v+1))) := by
  have ht := h.second
  rw [bracket,Nat.cast_one,Nat.cast_mul] at ht
  rw [derivative_mul,derivative_pow,C_eq_natCast,Nat.add_sub_cancel,pow_succ]
  have ha : (p:Polynomial R) = n + ((↑(v+1:ℕ)):Polynomial R) := by rw [hp,Nat.cast_add]
  rw [ha] at ht ⊢
  linear_combination g^v*ht

variable [IsDomain R] [CharZero R] [CharP K p] [Fact p.Prime]

theorem Balance.contract_multiple (φ : R →+* K) (h : Balance m n (k*p) f g l)
    (hp : p = n+(v+1)) :
    let F := f.map φ
    let G := g.map φ
    let L := l.map φ
    let W := contract p (L*G^(v+1))
    let T := G.map (frobenius K p)
    ((k:K[X])*W+X*derivative W)*T-X*derivative T*W = (k:K[X])*contract p (F^(m-1)*G^v)*T := by
  have hn : p ≠ 0 := by omega
  have he := h.multiple hp
  have hx := contract_euler φ hn he
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_natCast,map_X,← derivative_map] at hx
  have hc := congrArg (Polynomial.map φ) he
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_natCast,map_X,
    ← derivative_map,CharP.cast_eq_zero K[X] p,zero_mul] at hc
  let G := g.map φ
  let L := l.map φ
  let W := contract p (L*G^(v+1))
  let T := G.map (frobenius K p)
  have hw : expand K p W = L*G^(v+1) :=
    expand_contract p ((mul_eq_zero.mp hc).resolve_left X_ne_zero) hn
  have ht : X*derivative T = contract p (X*derivative G*G^(p-1)) := by
    rw [show T = G.map (frobenius K p) from rfl,← contract_power hn]
    exact contract_power_euler φ hn g
  have hb : contract p (X*derivative G*L*G^v)*T = X*derivative T*W := by
    rw [ht]
    unfold T
    rw [← contract_mul_power hn,← contract_mul_expand hn,hw,show p-1 = n+v by omega,
      hp,pow_add,pow_add]
    congr 1
    ring
  have hs := congrArg (· + contract p ((k:K[X])*(l.map φ*g.map φ^(v+1)))) hx
  rw [← contract_add hn,sub_add_cancel,contract_add hn,contract_nat hn,contract_nat hn] at hs
  dsimp only
  unfold T W G L at hb
  linear_combination (g.map φ).map (frobenius K p)*hs + hb

end J2.Good
