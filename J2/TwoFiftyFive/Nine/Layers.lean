module

public import J2.TwoFiftyFive.Nine.Pressure
public import J2.TwoRoots.Bracket

/-! # The first two equations on the heavy orbit after removing the common parameter -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {P Q W : Plane K} {J B L : K}
    {g l p q H Z : Polynomial K} {i j n : ℕ}

def bracket (g l : Polynomial K) := 2*g*derivative l-3*derivative g*l
def wedge (g l p q : Polynomial K) := 2*g*q-3*l*p
def tangent (g l p q : Polynomial K) := p*derivative l-derivative g*q

structure Layers (B L : K) (g l p q : Polynomial K) : Prop where
  nz : B ≠ 0
  source : L ≠ 0
  unit : g.coeff 0 ≠ 0
  first : g.natDegree ≤ 9
  second : l.natDegree ≤ 13
  third : p.natDegree ≤ 9
  fourth : q.natDegree ≤ 14
  initial : bracket g l = C L*X^21
  variation : C B*(X*(derivative (wedge g l p q)+4*tangent g l p q)-5*wedge g l p q) =
    6*X*bracket g l

theorem input_rows (h : output B P Q =
    MvPolynomial.C J*(x K+MvPolynomial.C B)^9*(y K^22*W)) (hv : x K^2 ∣ W-1) :
    let g := border P
    let l := border Q
    let p := coeffX P 1
    let q := coeffX Q 1
    (-(C B)*X*bracket g l = C J*(C B)^9*X^22) ∧
    -3*X*bracket g l-C B*(X*(derivative (wedge g l p q)+4*tangent g l p q)-5*wedge g l p q) =
      9*C J*(C B)^8*X^22 := by
  have hw : border W = 1 := by
    simpa using coeffX_eq hv (by decide : 0 < 2)
  have hx : border (MvPolynomial.pderiv 0 W) = 0 := by
    rw [border_dx,coeffX_eq hv (by decide : 1 < 2),← border_dx]
    simp
  have h₀ := congrArg border h
  have h₁ := congrArg (fun A => border (MvPolynomial.pderiv 0 A)) h
  dsimp only
  constructor
  · simpa [output,wr,border_dy,hw,bracket,map_ofNat] using h₀
  have hxy (P : Plane K) : border (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 P)) =
      derivative (coeffX P 1) := by rw [border_dx,coeffX_dy]
  have h₂ : MvPolynomial.pderiv 0 (2:Plane K) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) 2]; simp
  have h₃ : MvPolynomial.pderiv 0 (3:Plane K) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) 3]; simp
  norm_num [output,wr,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,
    map_ofNat,h₂,h₃,hw,hx,hxy,correction,side,border_dy] at h₁
  simp only [border_dx] at h₁
  norm_num [bracket,wedge,tangent,derivative_mul]
  linear_combination h₁

theorem layers (hb : B ≠ 0) (hj : J ≠ 0) (hn : (border P).coeff 0 ≠ 0)
    (hp : (border P).natDegree ≤ 9) (hq : (border Q).natDegree ≤ 13)
    (hr : (coeffX P 1).natDegree ≤ 9) (hs : (coeffX Q 1).natDegree ≤ 14)
    (h : output B P Q = MvPolynomial.C J*(x K+MvPolynomial.C B)^9*(y K^22*W))
    (hv : x K^2 ∣ W-1) :
    Layers B (-J*B^8) (border P) (border Q) (coeffX P 1) (coeffX Q 1) := by
  obtain ⟨h₀,h₁⟩ := input_rows h hv
  have hi : bracket (border P) (border Q) = C (-J*B^8)*X^21 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr hb)) X_ne_zero)
    rw [map_mul,map_neg,map_pow]
    linear_combination h₀
  refine ⟨hb,mul_ne_zero (neg_ne_zero.mpr hj) (pow_ne_zero _ hb),hn,hp,hq,hr,hs,hi,?_⟩
  rw [map_mul,map_neg,map_pow] at hi
  linear_combination -h₁-9*X*hi

theorem OrbitData.layers [CharZero K] [IsAlgClosed K] {T U : Plane K} {a : K} {f D : Polynomial K}
    (h : OrbitData P Q f a J) (ht : ExchangeRows 2 P T a D) (hu : ExchangeRows 3 Q U a D)
    (hj : localJac 4 6 T U = MvPolynomial.C (J/2)*x K^9*vertical D) :
    let A := layer 2 (a^2) T
    let F := layer 3 (a^2) U
    Layers (a^2) (-(J/2)*(a^2)^8) (border A) (border F) (coeffX A 1) (coeffX F 1) := by
  apply Nine.layers (pow_ne_zero _ h.nz) (div_ne_zero h.jn (by norm_num)) _ _ _ _ _
    (source ht hu hj) (focus_delta D).2
  · exact focus_unit ht.reflected (ht.starts h.first h.monic h.plus)
  · rw [← coeffX_zero]; exact focus_bound _ (-18) 0 9 (by decide)
  · rw [← coeffX_zero]; exact focus_bound _ (-27) 0 13 (by decide)
  · exact focus_bound _ (-18) 1 9 (by decide)
  · exact focus_bound _ (-27) 1 14 (by decide)

end J2.TwoFiftyFive.Nine
