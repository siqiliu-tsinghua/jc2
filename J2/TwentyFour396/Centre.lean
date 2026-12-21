module

public import J2.TwentyFour396.Height

/-! # The common centre at the finite axis, including its quadratic correction -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open TwoRoots

variable {K : Type*} [Field K] {d l v a β r : K} {w : Weight} {Y W : RatPlane K}

def pivot (d l v Y W : K) := d+Y⁻¹*(l+Y⁻¹*(v+W*Y⁻¹))

def axial (h D Y X : K) := (Y+1)*X^2-h*X-D

def offset (d l h D : K) := d^2+2*d*l-h*d-D

theorem choose_centre (ha : a ≠ 0) (hb : β ≠ 0) (r h D : K) :
    ∃ d l v : K, d ≠ 0 ∧ 1+β*d = 0 ∧ r = a*d*l ∧
      d^2*(l+v) = l*(d*(h-2*l)+D) := by
  let d := -β⁻¹
  let l := r/(a*d)
  have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
  refine ⟨d,l,l*(d*(h-2*l)+D)/d^2-l,hd,?_,?_,?_⟩
  · simp [d,hb]
  · rw [show l = r/(a*d) from rfl,mul_div_cancel₀ _ (mul_ne_zero ha hd)]
  rw [add_sub_cancel,mul_div_cancel₀ _ (pow_ne_zero _ hd)]

private theorem axis_expand {Y : K} (hy : Y ≠ 0) (d l v h D W : K) :
    let N := v+W*Y⁻¹
    let M := l+Y⁻¹*N
    let X := pivot d l v Y W
    axial h D Y X = d^2*Y+(offset d l h D+
      Y⁻¹*(2*d*N+M^2+M*(d+X-h))) := by
  dsimp only [axial,pivot,offset]
  linear_combination (2*d*(l+Y⁻¹*(v+W*Y⁻¹))+Y⁻¹*(l+Y⁻¹*(v+W*Y⁻¹))^2)*
    (mul_inv_cancel₀ hy)

private theorem axis_cancel {Y U : K} (hy : Y ≠ 0) (hb : 1+β*d = 0)
    (hU : d^2*v+l*U = 0) (a W R : K) :
    let N := v+W*Y⁻¹
    let M := l+Y⁻¹*N
    let X := pivot d l v Y W
    let Z := d^2*Y+(U+Y⁻¹*R)
    a*(1+β*X)*Z+a*d*l = Y⁻¹^2*(a*β*(d^2*W+N*U+M*R)) := by
  dsimp only [pivot]
  linear_combination a*(d^2*Y+(U+Y⁻¹*R)+d*l)*hb +
    a*β*Y⁻¹*hU + a*β*d^2*(l+Y⁻¹*(v+W*Y⁻¹))*(mul_inv_cancel₀ hy)

theorem finite_centre (hy : RatTop w Y 1) (hw : RatBound w W 0) (hd : d ≠ 0)
    (hb : 1+β*d = 0) (hr : r = a*d*l) {h D : K}
    (hc : d^2*(l+v) = l*(d*(h-2*l)+D)) :
    let φ := base K
    let X := pivot (φ d) (φ l) (φ v) Y W
    let Z := axial (φ h) (φ D) Y X
    RatTop w X 0 ∧ RatTop w Z 1 ∧ RatBound w (φ a*(1+φ β*X)*Z+φ r) (-2) := by
  let φ := base K
  let N := φ v+W*Y⁻¹
  let M := φ l+Y⁻¹*N
  let X := pivot (φ d) (φ l) (φ v) Y W
  let U := offset (φ d) (φ l) (φ h) (φ D)
  let R := 2*φ d*N+M^2+M*(φ d+X-φ h)
  have hi := hy.inverse
  have hn : RatBound w N 0 := (rat_base _ _).add ((hw.mul hi).mono (by decide))
  have hm : RatBound w M 0 := (rat_base _ _).add ((hi.mul hn).mono (by decide))
  have hx : RatTop w X 0 := (RatTop.scalar w hd).add (hi.mul hm) (by decide)
  have hu : RatBound w U 0 := by
    simpa only [U,offset,map_sub,map_add,map_mul,map_pow,map_ofNat] using
      rat_base w (offset d l h D)
  have h₂ : RatBound w (2*φ d) 0 := by simpa only [map_mul,map_ofNat] using rat_base w (2*d)
  have ht : RatBound w R 0 := ((h₂.mul hn).add (hm.pow 2)).add
    (hm.mul (((rat_base _ _).add hx.bound).sub (rat_base _ _)))
  have he : φ d^2*φ v+φ l*U = 0 := by
    have hv : d^2*v+l*offset d l h D = 0 := by unfold offset; linear_combination hc
    simpa only [U,offset,map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ hv
  have hb' : 1+φ β*φ d = 0 := by simpa only [map_add,map_one,map_mul,map_zero] using congrArg φ hb
  dsimp only
  rw [axis_expand hy.ne,hr,map_mul,map_mul,axis_cancel hy.ne hb' he]
  have hk := (RatTop.scalar w hd).pow 2
  exact ⟨hx,(hk.mul hy).add (hu.add ((hi.mul ht).mono (by decide))) (by decide),
    (hi.pow 2).mul (((rat_base _ _).mul (rat_base _ _)).mul
      (((hk.bound.mul hw).add (hn.mul hu)).add (hm.mul ht)))⟩

end J2.TwentyFour396
