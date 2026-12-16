module

public import J2.Critical.Lateral

/-! # Ruling out the eighth-row deviation at a simple root -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good FoldPlane

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {P Q H L A B : Plane K} {U V W : Plane (ResidueField O)}
    {a b c d : K} {n k : ℕ}

theorem border_lateral (r : ℕ) (P : Plane K) :
    border (lateral r P) = (r:Polynomial K)*border P-X*derivative (border P) := by
  rw [lateral,map_sub,map_mul,map_natCast,map_mul,border_y,border_dy]

theorem simple_square {f : K[X]} (hp : border P = f^2)
    (ha : f.eval a = 0) : (border (lateral 8 P)).eval a = 0 ∧
    (derivative (border (lateral 8 P))).eval a = -2*a*(derivative f).eval a^2 := by
  rw [border_lateral,hp,sq]
  simp only [map_sub,derivative_mul,derivative_X,map_add,eval_mul,eval_add,eval_sub,
    ha,eval_X,eval_one]
  constructor <;> ring

theorem agree_head (hh : Agree 9 P (H^2+MvPolynomial.C c*diag K 8)) :
    border P = (border H)^2 := by
  obtain ⟨M,hm⟩ := hh
  have he := congrArg border hm
  simpa only [diag,map_sub,map_mul,map_add,map_pow,border_x,zero_pow (by decide : 8 ≠ 0),
    zero_pow (by decide : 9 ≠ 0),zero_mul,mul_zero,add_zero,sub_eq_zero] using he

/-- A simple nonzero zero of the leading root obstructs an isolated
    eighth-row deviation from the cube after simultaneous reduction. -/
theorem eighth [IsAlgClosed K] {α s t : ResidueField O} {f : K[X]}
    (hp : RedPlane O P U) (hq : RedPlane O Q V) (ha : Red O a α) (he : border P = f^2)
    (hr : f.eval a = 0) (h₂ : (2 : ResidueField O) ≠ 0) (hα : α ≠ 0)
    (hu : Agree 9 U (W^2+MvPolynomial.C s*diag _ 8))
    (hv : Agree 9 V (W^3+MvPolynomial.C t*(diag _ 8*W)))
    (hroot : (border W).eval α = 0) (hsep : (derivative (border W)).eval α ≠ 0)
    (hc : c ≠ 0) (hj : cross 8 12 P Q = MvPolynomial.C c*(x K^6*y K^17)) : t = 0 := by
  have hg := simple_square (agree_head hu) hroot
  have hn : (derivative (border (lateral 8 U))).eval α ≠ 0 := by
    rw [hg.2]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₂) hα) (pow_ne_zero 2 hsep)
  have hy : RedPlane O (y K) (y (ResidueField O)) :=
    ⟨y O,MvPolynomial.map_X _ _,MvPolynomial.map_X _ _⟩
  have hdiv : lateral 8 P ∣ radial 8 P * lateral 12 Q - MvPolynomial.C c*(x K^6*y K^17) := by
    rw [← hj,cross,Nat.cast_ofNat,sub_sub_cancel]
    exact dvd_mul_right _ _
  have hunit : (border (y (ResidueField O)^17)).eval α ≠ 0 := by
    rw [map_pow,border_y,eval_pow,eval_X]
    exact pow_ne_zero 17 hα
  have ht := late (red_lateral hp 8) ha (simple_square he hr).1 hn
    (hp.radial 8) (red_lateral hq 12) (hy.pow 17) hc hunit hdiv (by decide : 6 < 8) (remainder hu hv h₂)
  rw [map_mul,map_mul,border_C,map_pow,border_y,border_lateral,eval_mul,eval_mul,
    eval_C,eval_pow,eval_X,eval_sub,eval_mul,hroot,mul_zero,zero_sub,eval_mul,eval_X] at ht
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right
    (neg_ne_zero.mpr (mul_ne_zero hα hsep)))).resolve_right (pow_ne_zero 8 hα)

end J2.Critical
