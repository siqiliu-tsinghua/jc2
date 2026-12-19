module

public import J2.Residue.Exact
public import J2.Coefficients.Horizontal
import J2.TwoRoots.Bracket
import J2.Quintic.Shift

/-! # A rational primitive at the resonant row of a local Jacobian

Clear the logarithmic derivative of the second coordinate only through the
row being read. At weight twice that of the first coordinate the radial
term drops out. -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q S : Plane K} {i n : ℕ}
    {B : Polynomial K} {E F : ℤ} {J : K}

namespace FirstQuotient

def Flat (n : ℕ) (P : Plane K) (B : Polynomial K) : Prop :=
  ∀ i ≤ n, coeffX P i = if i = 0 then B else 0

theorem clear (Q : Plane K) (n : ℕ) :
    ∃ S, Flat n (Q*S) (border Q^(n+1)) := by
  let A := vertical (border Q)
  have hx : x K ∣ A-Q := x_dvd (by simp [A])
  have hh := sub_dvd_pow_sub_pow A (A-Q) (n+1)
  rw [sub_sub_cancel] at hh
  obtain ⟨S,hs⟩ := hh
  refine ⟨S,fun i hi => ?_⟩
  have hd : x K^(n+1) ∣ vertical (border Q^(n+1))-Q*S := by
    rw [map_pow,← hs,sub_sub_cancel]
    exact pow_dvd_pow_of_dvd hx _
  rw [← coeffX_eq hd (by omega : i < n+1),coeffX_vertical]

theorem Flat.mul (h : Flat n S B) (hi : i ≤ n) (U : Plane K) :
    coeffX (S*U) i = B*coeffX U i := by
  rw [coeffX_mul,Finset.sum_eq_single_of_mem 0 (by simp),h _ (by omega),ite_eq_left rfl,Nat.sub_zero]
  intro j hj hj'
  rw [h _ (by have := Finset.mem_range.mp hj;omega),ite_eq_right hj',zero_mul]

theorem Flat.dy (h : Flat n S B) : Flat n (pderiv 1 S) (Polynomial.derivative B) := by
  intro i hi
  rw [coeffX_dy,h _ hi]
  split <;> simp

theorem Flat.rad (h : Flat n S B) : Flat n (radial 0 S) 0 := by
  intro i hi
  rw [coeffX_radial,h _ hi]
  split <;> simp_all

theorem identity (P Q S : Plane K) (E F : ℤ) :
    (Q*S)*radial (2*E) (P^2*pderiv 1 Q*S) -
      ((Q*S)*pderiv 1 (P^2*radial F Q*S) - pderiv 1 (Q*S)*(P^2*radial F Q*S)) =
    (Q*S)*(2*(P*S)*localJac E F P Q) + radial 0 (Q*S)*(P^2*pderiv 1 Q*S) := by
  have hc : pderiv 1 (F:Plane K) = 0 := by rw [← map_intCast (C : K →+* Plane K),pderiv_C]
  simp only [localJac,radial,pow_two,pderiv_mul,map_sub,hc,
    pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),x]
  rw [pderiv_comm 0 1]
  push_cast
  ring

theorem extract (hs : Flat (i+1) (Q*S) B) (he : 2*E = ((i+1:ℕ):ℤ))
    (hj : localJac E F P Q = C J*x K^i) :
    ∃ A : Polynomial K, Polynomial.derivative A*B - A*Polynomial.derivative B =
      Polynomial.C (-(2*J))*B*coeffX (P*S) 1 := by
  have ht := congrArg (fun T => coeffX T (i+1)) (identity P Q S E F)
  change coeffX _ _ = coeffX _ _ at ht
  rw [coeffX_sub,coeffX_sub,coeffX_add,hs.mul le_rfl,hs.mul le_rfl,hs.dy.mul le_rfl,
    hs.mul le_rfl,hs.rad.mul le_rfl,zero_mul,add_zero,coeffX_radial,he,Int.cast_natCast,
    sub_self,zero_mul,mul_zero,hj,coeffX_dy] at ht
  have hx : 2*(P*S)*(C J*x K^i) = x K^i*(vertical (Polynomial.C (2*J))*(P*S)) := by
    simp [map_ofNat]
    ring
  rw [hx,coeffX_pad,coeffX_vertical_mul] at ht
  refine ⟨coeffX (P^2*radial F Q*S) (i+1),?_⟩
  rw [map_neg]
  linear_combination -ht

end FirstQuotient

open Polynomial in
theorem ExactDerivative.cross {r d u v : K[X]} (h : ExactDerivative r d) (hd : d ≠ 0)
    (he : r*v = u*d) : ExactDerivative u v := by
  obtain ⟨f,g,hg,hh⟩ := h
  refine ⟨f,g,hg,mul_left_cancel₀ hd ?_⟩
  linear_combination v*hh + g^2*he

open Polynomial in
theorem ExactDerivative.linear {r d u v : K[X]} (h : ExactDerivative r d)
    (h' : ExactDerivative u d) (a b : K[X]) (ha : derivative a = 0) (hb : derivative b = 0)
    (he : v = a*r+b*u) : ExactDerivative v d := by
  obtain ⟨f,g,hg,hh⟩ := h
  obtain ⟨p,q,hq,hp⟩ := h'
  refine ⟨a*f*q+b*p*g,g*q,mul_ne_zero hg hq,?_⟩
  simp only [he,map_add,derivative_mul,ha,hb]
  linear_combination a*q^2*hh + b*g^2*hp

open FirstQuotient in
/-- The first coefficient of P/Q is a rational derivative if the
Jacobian source is one row earlier than the weight of P². -/
theorem exact_first_quotient [CharZero K] (he : 2*E = ((i+1:ℕ):ℤ))
    (hj : localJac E F P Q = C J*x K^i) (hn : J ≠ 0) (hq : border Q ≠ 0) :
    ExactDerivative (coeffX P 1*border Q - border P*coeffX Q 1) (border Q^2) := by
  obtain ⟨S,hs⟩ := FirstQuotient.clear Q (i+1)
  let B := border Q^(i+1+1)
  have hb : B ≠ 0 := pow_ne_zero _ hq
  obtain ⟨A,ha⟩ := extract hs he hj
  have ht : ExactDerivative (coeffX (P*S) 1) B := by
    let c := -(2*J)
    have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hn)
    refine ⟨Polynomial.C c⁻¹*A,B,hb,?_⟩
    rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
      mul_assoc, mul_assoc (Polynomial.C _),← mul_sub]
    change Polynomial.C c⁻¹*(_ - _)*_ = _
    rw [ha,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one]
    ring
  apply ht.cross hb
  have h₀ : border Q * border S = B := by simpa [B] using hs 0 (by omega)
  have h₁ : B*coeffX P 1 = border Q*coeffX (P*S) 1 + coeffX Q 1*(border P*border S) := by
    rw [← hs.mul (by omega : 1 ≤ i+1) P,mul_right_comm, mul_assoc,coeffX_mul]
    simp [Finset.sum_range_succ]
  linear_combination -(border Q)*h₁ - coeffX Q 1*border P*h₀

end J2.Residue
