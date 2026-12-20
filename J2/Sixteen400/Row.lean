module

public import J2.Sixteen400.Lift
public import J2.CommonRow.Select
public import J2.Residue.Terminal

/-! # The corrected quartic and the fourteenth equation -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open CommonRow

omit [CharZero K] [IsAlgClosed K] in
private theorem form {E : ℕ → Plane K → Plane K → Plane K} (h : Expansion 3 4 E)
    (P Q : Plane K) :
    ∃ (a b c : K) (V : Plane K), E 4 P Q = Q^3-P^4-
      MvPolynomial.C a*x K^4*P*Q^2-MvPolynomial.C b*x K^8*P^2*Q-
      MvPolynomial.C c*x K^12*P^3+x K^16*V := by
  induction h with
  | base => exact ⟨0,0,0,0,by simp⟩
  | @sub E u v k _ hk he α ih =>
    obtain ⟨a,b,c,V,hV⟩ := ih
    dsimp only
    rw [hV]
    by_cases hu : 4 ≤ k
    · refine ⟨a,b,c,V-MvPolynomial.C α*(x K^(k*4-16)*(P^u*Q^v)),?_⟩
      rw [show k*4 = 16+(k*4-16) by omega,pow_add,Nat.add_sub_cancel_left]
      ring
    rcases (by rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with h|h|h <;> omega : k = 1 ∧ u = 1 ∧ v = 2 ∨ k = 2 ∧ u = 2 ∧ v = 1 ∨
      k = 3 ∧ u = 3 ∧ v = 0) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨a+α,b,c,V,by rw [map_add];ring⟩
    · exact ⟨a,b+α,c,V,by rw [map_add];ring⟩
    exact ⟨a,b,c+α,V,by rw [map_add];ring⟩

omit [IsAlgClosed K] in
theorem row (h : Face 3 4 4 14 16 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ (d : K) (A B H : Plane K),
      let R := Q-MvPolynomial.C d*x K^4*P
      R^3-P^4-A*x K^8*P^2*R-B*x K^12*P^3 = x K^14*H ∧
      12*f^3*derivative (border H) - derivative (f^3)*(34*border H) = 3*C J*f^8 := by
  have ht : Normalized 3 4 4 14 P Q f :=
    ⟨by decide,by decide,by decide,h.monic.ne_zero,h.first,h.second,
      C J,C_ne_zero.mpr h.jn,MvPolynomial.C J,h.equation.trans (mul_comm _ _),border_C _⟩
  obtain ⟨E,g,e,_,W,hw,rfl⟩ := ht.select_simple (by decide) (by decide) (by decide) hz
  obtain ⟨a,b,c,V,hV⟩ := form e P Q
  obtain ⟨_,Y,hy,hY⟩ := e.jac (by decide) (by decide : 0 < 4) h.monic.ne_zero
    one_ne_zero (by simpa using h.second) h.jn h.equation
  change localJac 12 48 P (E 4 P Q) = x K^14*Y at hy
  rw [hw,show localJac 12 48 P (x K^14*W) = x K^14*localJac 12 34 P W from
    localJac_pad (by decide : (34:ℤ) ≤ 48) 12 P W] at hy
  have he := congrArg border (mul_left_cancel₀
    (pow_ne_zero 14 (MvPolynomial.X_ne_zero (R := K) 0)) hy)
  rw [border_localJac,h.first,hY] at he
  obtain ⟨d,hd⟩ : ∃ d : K, a = 3*d := ⟨a/3,by ring⟩
  subst a
  let α : Plane K := MvPolynomial.C d
  refine ⟨d,MvPolynomial.C b+3*α^2,MvPolynomial.C c+MvPolynomial.C b*α+2*α^3,
    W-x K^2*V,?_,?_⟩
  · rw [hw,map_mul,map_ofNat] at hV
    unfold α
    linear_combination -hV
  simpa [map_ofNat] using he

end J2.Sixteen400
