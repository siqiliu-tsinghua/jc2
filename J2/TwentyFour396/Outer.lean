module

public import J2.TwentyFour396.AtPanel
import J2.Factors

/-! # The cubic and linear alternatives at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P : Plane K} {a h D z c : K} {d : ℤ}

private theorem panel_cap (g : Span P 3) (hu : Top (dir 1 0) (adjust a h D) d)
    (hh : RatBound (dir 1 0) (atPair (base K)
      (embed K (x K)^3/embed K (adjust a h D)) (embed K (x K)) P) (27*(3-d))) (μ : K) :
    Bound (dir 1 0) (panel a h D μ 3 P) 9 := by
  apply RatBound.poly
  rw [at_panel_self g hu.nonzero]
  have hx : Top (dir 1 0) (x K) 1 := t_x _
  have ht := (RatBound.of_poly hu.bound).div (hx.pow 3)
  rw [map_pow] at ht
  exact ((rat_base _ μ).mul (((RatBound.of_poly hx.bound).pow 9).mul
    ((ht.pow 27).mul hh))).mono (by norm_num; omega)

theorem Span.cubic (g : Span P 3) (ha : a ≠ 0) (hp : Bound (dir 3 1) P 81) (μ : K) :
    Bound (dir 1 0) (panel a 0 0 μ 3 P) 9 := by
  have hy : Top (dir 1 0) (y K+1) 0 := by
    refine top_of_mem ((bound_y K _).add (b_one _)) (m := 0) ?_ ?_
    · simp [mem_support_iff,y]
    · simp [wt_pair]
  have hu : Top (dir 1 0) (adjust a 0 0) 0 := by simpa [adjust] using hy.C_mul ha
  have hx : RatBound (dir 1 0) (embed K (x K)) 1 := RatBound.of_poly (bound_x K _)
  exact panel_cap g hu (RatBound.subst hp ((hx.pow 3).div hu) hx) μ

theorem single_adjust (ha : a ≠ 0) (z c : K) :
    adjust a ((-z/a)*c) (-z/a) =
      C z*x K^2+(C (z*c)*x K+C a*(y K+1)) := by
  have hc : (C a : Plane K)*C (-z/a) = -C z := by
    rw [← map_mul,mul_comm,div_mul_cancel₀ _ ha,map_neg]
  rw [adjust,map_mul,map_mul]
  linear_combination -(C c*x K+x K^2)*hc

theorem Span.single (g : Span P 3) (ha : a ≠ 0) (hz : z ≠ 0)
    (hp : Bound (dir 1 (-1)) (center c (slide z P)) 27) (μ : K) :
    Bound (dir 1 0) (panel a ((-z/a)*c) (-z/a) μ 3 P) 9 := by
  let U := adjust a ((-z/a)*c) (-z/a)
  have hx : Top (dir 1 0) (x K) 1 := t_x _
  have hv : Bound (dir 1 0) (C a*(y K+1)) 0 :=
    ((bound_y _ _).add (b_one _)).C_mul _
  have hu : Top (dir 1 0) U 2 := by
    rw [show U = _ from single_adjust ha z c]
    exact t_add ((hx.pow 2).C_mul hz) ((hx.bound.C_mul _).add (hv.mono (by decide))) (by decide)
  have he : Bound (dir 1 0) ((x K-C c)*U-C z*x K^3) 1 := by
    rw [show (x K-C c)*U-C z*x K^3 = x K*(C a*(y K+1))-C (z*c^2)*x K-
        C c*(C a*(y K+1)) by
      rw [show U = _ from single_adjust ha z c]
      simp only [map_mul,map_pow]; ring]
    exact ((hx.bound.mul hv).sub (hx.bound.C_mul _)).sub ((hv.C_mul _).mono (by decide))
  apply panel_cap g hu
  rw [← at_slide (base K) c z]
  apply RatBound.subst hp (((RatBound.of_poly hx.bound).pow 3).div hu)
  have hh := (RatBound.of_poly he).div hu
  rw [map_sub,map_mul,map_sub,map_mul,map_pow] at hh
  change RatBound _ (((embed K (x K)-base K c)*embed K U-base K z*embed K (x K)^3) / embed K U) _ at hh
  change RatBound _ (embed K (x K)-base K z*(embed K (x K)^3/embed K U)-base K c) _
  convert hh using 1
  · have hn := (map_ne_zero_iff _ (inj K)).mpr hu.nonzero
    field_simp
    ring
  · decide

end J2.TwentyFour396
