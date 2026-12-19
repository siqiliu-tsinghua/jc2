module

public import J2.ThreeEightyFour.AtlasSpot

/-! # The axial and double-root directions in folded coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

abbrev axisFour := inward 4 1

def retract (a b c z w : K) (H W : Plane K) :=
  W - subst H 0 (quint a b c z w)

theorem retract_quint (a b c z w : K) (H W : Plane K) :
    subst H (retract a b c z w H W) (quint a b c z w) = W := by
  simp only [retract,quint,stem,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
  ring

theorem retract_border (a b c z w : K) (hh : border H = 0) (W : Plane K) :
    border (retract a b c z w H W) = border W-Polynomial.C z := by
  simp [retract,quint,stem,hh]

theorem retract_fold (a b c z w : K) (H W R : Plane K) :
    subst H (retract a b c z w H W) (fold a b c z w R) = subst H W R := by
  rw [fold,subst_subst,subst_x,retract_quint]

structure Axial (P Q T : Plane K) (z : K) : Prop where
  chart : Spot axisFour (x K) T (-z)
  straight : border T = Polynomial.X-Polynomial.C z
  first : Bound axisFour (subst (x K) T P) (-16)
  second : Bound axisFour (subst (x K) T Q) (-24)

structure DoubleSite (P Q H T : Plane K) (z v : K) : Prop where
  chart : Spot light H T (v-z)
  first : Bound light (subst H T P) (-44)
  second : Bound light (subst H T Q) (-66)
  source : Top light (subst H T (localJac 16 24 P Q)) (-99)

theorem Frame.axis (h : Frame R G S a b c z v w d J) :
    ∃ T, Axial (fold a b c z w R) (fold a b c z w G) T z := by
  have hs : border (retract a b c z w (x K) (y K)) = Polynomial.X-Polynomial.C z :=
    by rw [retract_border _ _ _ _ _ border_x,border_y]
  refine ⟨retract a b c z w (x K) (y K),
    ⟨by decide,by decide,⟨1,by rw [mul_one],by simp⟩,by simp [hs],by simp [hs]⟩,hs,?_,?_⟩
  · rw [retract_fold,subst_id]
    exact h.left
  · rw [retract_fold,subst_id]
    exact h.right

theorem Frame.double [CharZero K] (h : Frame R G S a b c z v w d J) :
    ∃ H T, DoubleSite (fold a b c z w R) (fold a b c z w G) H T z v := by
  obtain ⟨t,W,ht,hw,hr,hg⟩ := h.far
  have hn : t ≠ 0 := fun hz => h.vn (by rw [← ht,hz]; norm_num)
  let H := x K*W
  let T := retract a b c z w H (W^4)
  have hs : border T = (Polynomial.X + Polynomial.C t)^4 - Polynomial.C z := by
    unfold T
    rw [retract_border a b c z w (show border H = 0 by simp [H]),
      map_pow,hw]
  have hu : (border W).eval 0 ≠ 0 := by simp [hw,hn]
  have hh : Spot light H T (v-z) := by
    refine ⟨by decide,by decide,⟨W,rfl,hu⟩,by simp [hs,ht],?_⟩
    norm_num [hs,Polynomial.derivative_pow,hn]
  refine ⟨H,T,hh,?_,?_,?_⟩
  · unfold T
    rw [retract_fold]
    exact hr
  · unfold T
    rw [retract_fold]
    exact hg
  · unfold T
    rw [h.folded_jac,map_mul,map_mul,map_pow,subst_x,subst_C,retract_quint]
    exact ((hh.uniform.pow 33).C_mul h.jn).mul ((hh.unit hu).pow 4)

theorem DoubleSite.q_top (h : DoubleSite P Q H T z v) : Top light (subst H T Q) (-66) := by
  refine ⟨h.second,fun hz => ?_⟩
  have ht := h.chart.bracket h.first (h.second.drop hz) 16 24
  exact absurd (h.source.le ht) (by decide)

theorem DoubleSite.norm_top [CharZero K] (h : DoubleSite P Q H T z v) :
    Top light (subst H T (Q^2-P^3)) (-132) := by
  refine ⟨by rw [map_sub,map_pow,map_pow]; exact (h.second.pow 2).sub (h.first.pow 3),
    fun hz => ?_⟩
  have hb : Bound light (subst H T (Q^2-P^3)) (-132) := by
    rw [map_sub,map_pow,map_pow]
    exact (h.second.pow 2).sub (h.first.pow 3)
  have hh := h.chart.bracket h.first (hb.drop hz) 16 48
  rw [norm_jac,map_mul,map_ofNat,map_mul,← map_ofNat (C : K →+* Plane K)] at hh
  have hs := (h.q_top.mul h.source).C_mul (by norm_num : (2:K) ≠ 0)
  exact absurd (hs.le hh) (by decide)

end J2.ThreeEightyFour.Atlas
