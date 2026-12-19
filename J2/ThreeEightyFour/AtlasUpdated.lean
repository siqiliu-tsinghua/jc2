module

public import J2.ThreeEightyFour.AtlasAdjust
import J2.Local.Corrections

/-! # Corrected outputs on the same pair of charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem total_vanish (P : Plane K) : Bound hor P 0 := by
  intro m _
  rw [wt_inward]
  omega

theorem RayData.adjust_left (h : RayData P 2 d) (t : K) : RayData (adjustP t P) 2 d := by
  have ht : Bound hor (C t*x K^16) (-16) := ((bound_x K hor).pow 16).C_mul _
  obtain ⟨a,ha,hh⟩ := h.head
  refine ⟨h.along.add (ht.mono (by decide)),h.across.add ?_,a,ha,?_⟩
  · exact ((((bound_x K (inward 2 1)).pow 16).C_mul _).mono (by decide))
  · rw [adjustP,map_add,ht.face_zero (by decide),add_zero,hh]

theorem RayData.adjust_right (h : RayData Q 3 d) (hp : RayData P 2 d) (t e : K) :
    RayData (adjustQ t e P Q) 3 d := by
  have ht : Bound hor (C t*(x K^8*P)) (-16) :=
    (((bound_x K hor).pow 8).mul hp.along).C_mul _
  have he : Bound hor (C e*x K^24) (-24) := ((bound_x K hor).pow 24).C_mul _
  have hx := bound_x K (inward 2 1)
  obtain ⟨a,ha,hh⟩ := h.head
  refine ⟨(h.along.sub (ht.mono (by decide))).sub (he.mono (by decide)),
    (h.across.sub ((((hx.pow 8).mul hp.across).C_mul _).mono (by decide))).sub
      (((hx.pow 24).C_mul _).mono (by decide)),a,ha,?_⟩
  rw [adjustQ,map_sub,map_sub,ht.face_zero (by decide),he.face_zero (by decide),
    sub_zero,sub_zero,hh]

theorem fold_adjustP (a b c z w t : K) (P : Plane K) :
    fold a b c z w (adjustP t P) = adjustP t (fold a b c z w P) := by
  simp only [fold,adjustP,map_add,map_pow,map_mul,subst_C,subst_x]

theorem fold_adjustQ (a b c z w t e : K) (P Q : Plane K) :
    fold a b c z w (adjustQ t e P Q) = adjustQ t e (fold a b c z w P) (fold a b c z w Q) := by
  simp only [fold,adjustQ,map_sub,map_pow,map_mul,subst_C,subst_x]

theorem Frame.adjust (h : Frame R G S a b c z v w d J) (t e l : K) :
    Frame (adjustP t R) (adjustQ e l R G) S a b c z v w d J := by
  have hx := bound_x K (inward 4 1)
  have hy := bound_x K (dir 1 1)
  refine ⟨h.an,h.bn,h.zn,h.vn,h.diff,h.dn,h.jn,h.left.add ((hx.pow 16).C_mul _),
    (h.right.sub (((hx.pow 8).mul h.left).C_mul _)).sub ((hx.pow 24).C_mul _),
    h.far.adjust t e l,by rw [border_adjustP,h.edge],by rw [border_adjustQ,h.mate],
    by rw [adjust_jac,h.equation],?_,?_,?_,?_,h.root,h.start,?_⟩
  · rw [fold_adjustP]
    exact h.small.add ((hy.pow 16).C_mul _)
  · rw [fold_adjustQ]
    exact (h.large.sub (((hy.pow 8).mul h.small).C_mul _)).sub ((hy.pow 24).C_mul _)
  · rw [fold_adjustP]
    exact h.first.adjust_left t
  · rw [fold_adjustQ]
    exact h.second.adjust_right h.first e l
  · rw [fold_adjustP,adjustP,add_sub_right_comm]
    exact dvd_add h.square (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)

theorem border_fold (h : border R = seed z v^r) (a b c w : K) :
    border (fold a b c z w R) = bud z v^r := by
  rw [fold,border_subst,h,Polynomial.pow_comp]
  simp [quint,stem,bud]

theorem Frame.folded_jac (h : Frame R G S a b c z v w d J) :
    localJac 16 24 (fold a b c z w R) (fold a b c z w G) =
      C J*x K^33*quint a b c z w := by
  rw [fold,fold,localJac_subst_y,h.equation,quint_dy,map_mul,map_mul,map_pow,
    subst_C,subst_x,subst_y,mul_one]

theorem Frame.updated [CharZero K] (h : Frame R G S a b c z v w d J) :
    ∃ U V, Frame U V S a b c z v w d J ∧
      Bound hor (fold a b c z w V ^ 2 - fold a b c z w U ^ 3) (-38) := by
  obtain ⟨f,hf⟩ := h.first.guide h.dn
  obtain ⟨g,hg⟩ := h.second.companion
  have hs : Sweep (fold a b c z w R) (fold a b c z w G) f g d := by
    refine ⟨hf,hg,?_,?_⟩
    · rw [h.folded_jac]
      exact (((bound_x K hor).pow 33).C_mul _).mul (total_vanish _)
    · rw [map_sub,map_pow,map_pow,border_fold h.edge,border_fold h.mate]
      ring
  obtain ⟨t,e,l,hu⟩ := hs.corrected
  refine ⟨_,_,h.adjust t e l,?_⟩
  rw [fold_adjustQ,fold_adjustP]
  exact hu

end J2.ThreeEightyFour.Atlas
