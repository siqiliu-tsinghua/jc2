module

public import J2.Octuple380.Source

/-! # The transverse parameter along the central face -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J e : K} {i j m n k l : ℕ}

def centerRay (a b : K) : Plane K := C a + x K^2*(C b+x K*y K)

theorem next (d u e : K) (W : Plane K) :
    curve d u e (x K^2*W) = C (d*u^2+e)+x K^2*(C d*W*(x K^2*W-2*C u)) := by
  simp only [curve,map_add,map_mul,map_pow]
  ring

theorem expand_center (a b d u e : K) :
    ∃ (V Z : Plane K), border V = Polynomial.C 1 ∧ border Z = Polynomial.C 1*Polynomial.X ∧
      V = 1 - x K^2*curve d u e (x K^2*centerRay a b) ∧
      x K^3*Z+C (b-a*(d*u^2+e))*x K^2*V+C a*V^2 = centerRay a b*V^3 := by
  let L := centerRay a b
  let H := curve d u e (x K^2*L)
  let N := C d*L*(x K^2*L-2*C u)
  let V := 1-x K^2*H
  let Z := V*(y K*V^2-x K*C b*H*(V+1)-x K*C a*(N-H^2))
  have hh : H = C (d*u^2+e)+x K^2*N := next d u e L
  have hb : border V = 1 := by simp [V]
  refine ⟨V,Z,by simp [hb],by simp [Z,hb],rfl,?_⟩
  have hl : centerRay a b = C a+x K^2*(C b+x K*y K) := rfl
  rw [hl,map_sub,map_mul]
  unfold Z V
  linear_combination C a*x K^2*(1-x K^2*H)*hh

theorem positioned (h : Focus P f) (d u e : K) :
    ∃ (a b : K) (V Z W S : Plane K),
      border V = Polynomial.C 1 ∧ border Z = Polynomial.C 1*Polynomial.X ∧ border S = f ∧
      V = 1-x K^2*curve d u e W ∧
      x K^5*Z+C b*x K^4*V+C a*x K^2*V^2 = W*V^3 ∧
      subst (x K) (x K*W) P = x K^54*S := by
  obtain ⟨a,b,S,hs,ht⟩ := h
  obtain ⟨V,Z,hv,hz,h₁,h₂⟩ := expand_center a b d u e
  refine ⟨a,b-a*(d*u^2+e),V,Z,x K^2*centerRay a b,S,hv,hz,hs,h₁,?_,?_⟩
  · linear_combination x K^2*h₂
  rw [← ht,centerRay]
  congr 2
  ring

end J2.Octuple380
