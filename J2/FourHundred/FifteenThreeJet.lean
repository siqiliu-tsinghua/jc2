module

public import J2.FourHundred.FifteenThreeExchange

/-! # The first free coefficient on the outer arc -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- The part of the outer arc depending only on the fifth power of the parameter. -/
def slow : K[X] →ₐ[K] Plane K := Polynomial.aeval (x K^5)

@[simp] theorem slow_X : slow (X : K[X]) = x K^5 := aeval_X _
@[simp] theorem slow_C (a : K) : slow (C a) = MvPolynomial.C a := aeval_C _ _

@[simp] theorem slow_border (p : K[X]) : border (slow p) = C (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval_add,map_add]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial]

/-- Retain the first term involving the second coordinate, which occurs at order 11. -/
def Jet (P : Plane K) (p : K[X]) (a : K) : Prop :=
  ∃ R, P = slow p+x K^11*R ∧ border R = C a*X

theorem Jet.of_slow (p : K[X]) : Jet (slow p) p 0 := ⟨0,by simp,by simp⟩

theorem Jet.constant (a : K) : Jet (MvPolynomial.C a) (C a) 0 := by
  simpa using of_slow (C a)

theorem Jet.at_zero (h : Jet P f a) : border P = C (f.eval 0) := by
  obtain ⟨R,rfl,_⟩ := h
  simp

theorem Jet.sub (h : Jet P f a) (k : Jet Q g b) : Jet (P-Q) (f-g) (a-b) := by
  obtain ⟨R,rfl,hr⟩ := h
  obtain ⟨S,rfl,hs⟩ := k
  exact ⟨R-S,by rw [map_sub]; ring,by rw [map_sub,hr,hs,map_sub,sub_mul]⟩

theorem Jet.mul (h : Jet P f a) (k : Jet Q g b) :
    Jet (P*Q) (f*g) (f.eval 0*b+a*g.eval 0) := by
  obtain ⟨R,rfl,hr⟩ := h
  obtain ⟨S,rfl,hs⟩ := k
  refine ⟨slow f*S+R*slow g+x K^11*(R*S),by rw [map_mul]; ring,?_⟩
  simp only [map_add,map_mul,hr,hs,slow_border,map_pow,border_x]
  ring

theorem Jet.shift (h : Jet P f a) (hn : 0 < n) :
    Jet (x K^(5*n)*P) (X^n*f) 0 := by
  have ht := (of_slow (X^n:K[X])).mul h
  simpa [zero_pow hn.ne',pow_mul] using ht

theorem Jet.square (h : Jet P f a) : Jet (P^2) (f^2) (2*f.eval 0*a) := by
  rw [sq,sq,show 2*f.eval 0*a = f.eval 0*a+a*f.eval 0 by ring]
  exact h.mul h

theorem Jet.cube (h : Jet P f a) : Jet (P^3) (f^3) (3*f.eval 0^2*a) := by
  have ht := h.square.mul h
  rw [eval_pow,← pow_succ,← pow_succ] at ht
  convert ht using 1
  ring

def outerArc (f : K[X]) := slow f+x K^11*y K

theorem outer_jet (f : K[X]) : Jet (outerArc f) f 1 := ⟨_,rfl,by simp⟩

def cofactor (g : K[X]) (Z : Plane K) :=
  Z^2-x K^10*MvPolynomial.C (g.coeff 3)-x K^15*(MvPolynomial.C (g.coeff 2)*Z)-
    x K^20*(MvPolynomial.C (g.coeff 1)*Z^2)-x K^25*(MvPolynomial.C (g.coeff 0)*Z^3)

theorem cofactor_jet (f g : K[X]) :
    ∃ p : K[X], p.eval 0 = f.eval 0^2 ∧
      Jet (cofactor g (outerArc f)) p (2*f.eval 0) := by
  have h := outer_jet f
  have he := (((h.square.sub ((Jet.constant (g.coeff 3)).shift (n:=2) (by decide))).sub
    (((Jet.constant (g.coeff 2)).mul h).shift (n:=3) (by decide))).sub
    (((Jet.constant (g.coeff 1)).mul h.square).shift (n:=4) (by decide))).sub
    (((Jet.constant (g.coeff 0)).mul h.cube).shift (n:=5) (by decide))
  simp only [sub_zero,mul_one] at he
  exact ⟨_,by simp,he⟩

end J2.FourHundred.FifteenThree
