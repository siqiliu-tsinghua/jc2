module

public import J2.Single21.Positive
public import J2.Direct.Unpad
public import J2.Cover.RationalProbe
public import J2.Parabolic.Eval

/-! # The inverse prefix at the original finite axis -/

@[expose] public section
noncomputable section
namespace J2.Single21
open MvPolynomial Residue

variable {K : Type*} [Field K] {a t b u v w : K}

def cubic (u v b w : K) := C u+C v*x K+C b*x K^2+C w*x K^3

def ray (u v b w : K) := x K^4*y K+cubic u v b w

theorem offset (u v b w : K) : Offset (cubic u v b w) 3 := by
  simpa [cubic] using ((((Offset.zero 3).add_term (l := 0) (by decide) u).add_term
    (l := 1) (by decide) v).add_term (l := 2) (by decide) b).add_term (l := 3) (by decide) w

theorem ray_border (u v b w : K) : border (ray u v b w) = Polynomial.C u := by
  simp [ray,cubic,border_x]

structure Coefficients (u v b w : K) : Prop where
  un : u ≠ 0
  bn : b ≠ 0
  relation : u*w+v*b = 0

theorem choose (ha : a ≠ 0) (hb : b ≠ 0) (t : K) :
    ∃ u v w : K, Coefficients u v b w ∧ a*u = -1 ∧ a*v+t = 0 := by
  exact ⟨-a⁻¹,-a⁻¹*t,-t*b,⟨neg_ne_zero.mpr (inv_ne_zero ha),hb,by ring⟩,
    by rw [mul_neg,mul_inv_cancel₀ ha],by rw [← mul_assoc,mul_neg,mul_inv_cancel₀ ha]; ring⟩

theorem Coefficients.regular (h : Coefficients u v b w) (hu : a*u = -1) (hv : a*v+t = 0) :
    x K^4 ∣ (1+C a*ray u v b w+C t*x K)*ray u v b w + C b*x K^2 := by
  let R := C b+C w*x K+x K^2*y K
  have hr : ray u v b w = C u+C v*x K+x K^2*R := by unfold ray cubic R; ring
  have eu := congrArg (C (σ := Fin 2)) hu
  have ev := congrArg (C (σ := Fin 2)) hv
  have ew := congrArg (C (σ := Fin 2)) h.relation
  simp only [map_mul,map_neg,map_one,map_zero,map_add] at eu ev ew
  have he : 1+C a*ray u v b w+C t*x K = C a*x K^2*R := by
    rw [hr]
    linear_combination eu+x K*ev
  refine ⟨C a*(y K*(C u+C v*x K)+C v*C w+R^2),?_⟩
  rw [he,hr]
  unfold R
  linear_combination C b*x K^2*eu+C a*x K^3*ew

end J2.Single21
