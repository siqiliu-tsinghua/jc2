module

public import J2.Eleven375.Fit
public import J2.TwoTwentyFour.Second

/-! # A single polynomial matching the axis and the tilted direction -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Residue Poles
open scoped Classical

open TwoTwentyFour.Second MvPolynomial

variable {K : Type*} [Field K] {p : Polynomial K} {z a : K}

theorem tilted (z a : K) (T : Plane K) :
    ∃ W, test 4 3 z a T (linear z a) = x K^4*W ∧ border W = Polynomial.X := by
  refine ⟨y K+x K^2*T,?_,by simp⟩
  simp only [test,linear,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

structure Probe (p : Polynomial K) (z a c : K) (G : Plane K) : Prop where
  small : Bound (dir 1 1) G 5
  axis : x K^5 ∣ zoom 5 1 (subst (x K) (y K+along p) G)
  top : ∀ T, ∃ W, test 4 3 z a T G = x K^16*W ∧
    border W = Polynomial.X^4-Polynomial.C c*Polynomial.X

theorem probe (hp : p.eval 0 = 0) (hz : z ≠ 0) (a : K) :
    ∃ c G, Probe p z a c G := by
  obtain ⟨b,c,d,e,u,h⟩ := zoom_fit hp hz a
  refine ⟨u,fit (x K) (linear z a) (C b) (C c) (C d) (C e) (C u),?_,h,?_⟩
  · have hl := linear_bound z a
    have hx := bound_x K (dir 1 1)
    exact ((hl.pow 4).mono (by decide)).sub ((((((hl.pow 5).C_mul b).add
      ((hx.mul (hl.pow 4)).C_mul c)).add (((hx.pow 2).mul (hl.pow 3)).C_mul d)).add
      (((hx.pow 3).mul (hl.pow 2)).C_mul e)).add (((hx.pow 4).mul hl).C_mul u))
  intro T
  obtain ⟨W,hw,hw'⟩ := tilted z a T
  refine ⟨W^4-(C b*x K^4*W^5+C c*x K^3*W^4+C d*x K^2*W^3+C e*x K*W^2+C u*W),?_,?_⟩
  · have h₁ : test 4 3 z a T (x K) = x K^3 := subst_x _ _
    have h₂ (b : K) : test 4 3 z a T (C b) = C b := subst_C _ _ _
    simp only [fit,map_pow,map_add,map_sub,map_mul,h₁,h₂,hw]
    ring
  simp [hw']

theorem tests (hp : p.eval 0 = 0) (hz : z ≠ 0) (a : K) (T : Plane K) :
    ∃ c G L W Z,
      Bound (dir 1 1) G 7 ∧ Bound (dir 1 1) L 11 ∧
      x K^5 ∣ zoom 5 1 (subst (x K) (y K+along p) G) ∧
      x K^10 ∣ zoom 5 1 (subst (x K) (y K+along p) L) ∧
      test 4 3 z a T G = x K^24*W ∧ test 4 3 z a T L = x K^36*Z ∧
      border W = Polynomial.X^2*(Polynomial.X^4-Polynomial.C c*Polynomial.X) ∧
      border Z = Polynomial.X*(Polynomial.X^4-Polynomial.C c*Polynomial.X)^2 := by
  obtain ⟨c,G,h⟩ := probe hp hz a
  obtain ⟨S,hs,hs'⟩ := h.top T
  obtain ⟨W,hw,hw'⟩ := tilted z a T
  have he := linear_bound z a
  refine ⟨c,(linear z a)^2*G,linear z a*G^2,W^2*S,W*S^2,
    (he.pow 2).mul h.small,he.mul (h.small.pow 2),?_,?_,?_,?_,?_,?_⟩
  · rw [map_mul,map_mul]
    exact dvd_mul_of_dvd_right h.axis _
  · rw [map_mul,map_mul,map_pow,map_pow,show x K^10 = (x K^5)^2 by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h.axis 2) _
  · rw [map_mul,map_pow,hw,hs]; ring
  · rw [map_mul,map_pow,hw,hs]; ring
  · rw [map_mul,map_pow,hw',hs']
  rw [map_mul,map_pow,hw',hs']

end J2.Eleven375
