module

public import J2.ThreeEightyFour.AtlasForkFour
import J2.Triangular

/-! # Reflection of the two local weights by an invertible tangent map -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

structure TangentMap (U V : Plane K) (a b : K) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  first : Bound (inward 1 1) (U-C a*x K) (-2)
  second : Bound (inward 1 1) (V-C b*y K) (-2)

variable {d e l : ℤ}

theorem narrow (h : Bound (inward 1 1) P d) (hl : 1 ≤ l) : Bound (inward l 1) P d := by
  intro i hi
  have ht := h i hi
  rw [wt_inward] at ht ⊢
  have := le_mul_of_one_le_left (Int.natCast_nonneg (i 1)) hl
  omega

theorem low_face (h : Bound (inward 1 1) (P-Q) d) (hl : 1 ≤ l) (he : d < e)
    (hq : IsWeightedHomogeneous (inward l 1) Q e) :
    face (inward l 1) e P = Q := by
  have hh := (narrow h hl).face_zero he
  rw [map_sub,show face (inward l 1) e Q = Q from hq.weightedHomogeneousComponent_same] at hh
  exact sub_eq_zero.mp hh

theorem low_bound (h : Bound (inward 1 1) (P-Q) d) (hl : 1 ≤ l) (he : d ≤ e)
    (hq : Bound (inward l 1) Q e) : Bound (inward l 1) P e := by
  simpa using ((narrow h hl).mono he).add hq

theorem TangentMap.first_face (h : TangentMap U V a b) (hl : 1 ≤ l) :
    face (inward l 1) (-1) U = C a*x K :=
  low_face h.first hl (by decide) ((isWeightedHomogeneous_X K (inward l 1) 0).C_mul _)

theorem TangentMap.second_face (h : TangentMap U V a b) :
    face (inward 1 1) (-1) V = C b*y K :=
  low_face h.second le_rfl (by decide) ((isWeightedHomogeneous_X K (inward 1 1) 1).C_mul _)

theorem TangentMap.auto [CharZero K] (h : TangentMap U V a b) (hl : 1 ≤ l) :
    IsAuto (face (inward l 1) (-1) U) (face (inward l 1) (-l) V) := by
  have he : pderiv 1 (face (inward l 1) (-l) V) = C b := by
    rw [← face_partial,inward_one,sub_self]
    have ht : Bound (inward 1 1) (pderiv 1 V - C b) (-1) := by
      simpa [y] using h.second.partial 1
    exact low_face ht hl (by decide) (isWeightedHomogeneous_C _ _)
  have hx : IsAuto (C a*x K) (y K) := auto_triangular' h.an (by simp [x])
  have hh := (auto_triangular h.bn he).comp hx
  simpa [h.first_face hl] using hh

theorem TangentMap.left (h : TangentMap U V a b) (hl : 1 ≤ l) : Bound (inward l 1) U (-1) :=
  low_bound h.first hl (by decide) ((bound_x K _).C_mul _)

theorem TangentMap.right (h : TangentMap U V a b) (hl : 1 ≤ l) (hu : l ≤ 2) :
    Bound (inward l 1) V (-l) :=
  low_bound h.second hl (by omega) ((bound_y K _).C_mul _)

theorem TangentMap.reflect [CharZero K] (h : TangentMap U V a b) (hl : 1 ≤ l) (hu : l ≤ 2)
    (hp : Bound (inward l 1) (subst U V P) d) : Bound (inward l 1) P d := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨i,hi⟩ := top_exists (inward l 1) hn
  apply hi.bound.mono
  by_contra! he
  have hh := hp.face_zero he
  rw [hi.bound.face_subst (h.left hl) (h.right hl hu)] at hh
  exact hi.ne ((h.auto hl).1 (hh.trans (map_zero _).symm))

end J2.ThreeEightyFour.Atlas
