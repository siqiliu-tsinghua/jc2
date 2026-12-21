module

public import J2.TwentyFour396.Early
public import J2.Poles.Cap
import J2.Poles.NestedSplit
import J2.Local.Right

/-! # Moving the reverse bounds to the smaller polynomial -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H : Plane K} {f L : K[X]} {J β : K}

structure Exterior (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 3 4 9 2 27 P Q f J where
  site : f.rootMultiplicity 0 = 24
  p : Bound (dir 1 1) P 81
  q : Bound (dir 1 1) Q 108

theorem center_bound {w : Weight} {u : ℤ} (h : Bound w P u) (hw : 0 ≤ w 1) (z : K) :
    Bound w (center z P) u :=
  h.subst (bound_x K _) (bound_center hw _)

theorem Stage.exterior (h : Stage P Q H f L J β) (hp : Box P 3) (hq : Box Q 4) (r : K) :
    Exterior (center β (slide r P)) (center β (slide r Q)) (f.comp (X+C β)) J := by
  refine ⟨(h.toFace.shear r (i := 1) (by decide)).translate β,?_,
    center_bound (far_slide hp.far _) (by decide) _,center_bound (far_slide hq.far _) (by decide) _⟩
  simpa [rootMultiplicity_eq_natTrailingDegree] using h.site

theorem Back.order72 (h : Back Q 72) (hp : Bound (dir 1 1) Q 108) (z : K) :
    (faceCol (dir 1 1) 108 (center z Q)).rootMultiplicity 0 = 72 := by
  have hh := (h.start (by decide)).shift (Q := shiftY 1 z) (by simp [shiftY])
  have he : reindex (dir 1 1) 108 1 (center z Q) = slide z (reindex (dir 1 1) 108 1 Q) := by
    simpa [center,slide,shiftY] using hp.reverse_shift (m := 0) (n := 1) (by decide) z
  rw [row_order_zero,faceCol,← (center_bound hp (by decide) z).border_reindex 1,he]
  exact hh.ord

namespace Exterior
variable (h : Exterior P Q f J)
include h

theorem tall : Tall P 27 2 (f^3) := by
  have hn := pow_ne_zero 3 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.site]; decide
  · rw [order_pow h.monic.ne_zero,h.site,natDegree_pow,h.degree]; decide
  · rw [natDegree_pow,h.degree]; decide

variable [CharZero K] [IsAlgClosed K]

theorem outward : Outward P 27 Q 36 36 ∧ RightOrders P 81 27 :=
  h.toFace.outward (by decide) (by decide) (by decide) (z := 0)
    (by rw [h.site]; decide) (by rw [h.site]; decide)

theorem sector : Poles.Sector P 81 27 := by
  refine ⟨by decide,by decide,h.outward.2.vertex,?_⟩
  intro w A hw hx ht hu z
  have hh := (h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 36)
    h.jn (by decide : (↑(61:ℕ):ℤ) = 27+36-2) h.equation).2 hw hx ht hu z
  omega

theorem transfer {w : Weight} {A B : ℤ} (hw : 0 < w 0) (ht : w 0*27 ≤ A)
    (he : 27*B = 36*A) (hq : Bound w Q B) : Bound w P A := by
  obtain ⟨a,ha⟩ := top_exists w (h.tall.first.top.nonzero)
  have hn : Q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_,(swapped h.toFace h.site).2.vertex⟩
  obtain ⟨b,hb⟩ := top_exists w hn
  have hh := hb.le hq
  apply ha.bound.mono
  by_contra! hlt
  have := h.outward.1 (.inr hw) (ht.trans_lt hlt) ha hb
  omega

theorem smaller72 (ho : (faceCol (dir 1 1) 108 Q).rootMultiplicity 0 = 72) :
    ∃ z : K, z ≠ 0 ∧ (faceCol (dir 1 1) 81 P).rootMultiplicity z = 27 := by
  have hp := top_of_mem h.p h.outward.2.vertex (by norm_num [wt_idx])
  have hq := top_of_mem h.q (swapped h.toFace h.site).2.vertex (by norm_num [wt_idx])
  have hd : (faceCol (dir 1 1) 81 P).natDegree = 81 :=
    Bound.faceCol_degree (m := 81) (w := dir 1 1) h.p h.outward.2.vertex (by decide) (by decide)
  have hb : Bound (dir 1 1) (localJac 27 36 P Q) 61 := by
    rw [show localJac 27 36 P Q = MvPolynomial.C J*x K^61 from h.equation]
    exact ((bound_x K (dir 1 1)).pow 61).C_mul _
  have hh := (hp.localRel hq hb (by decide)).orders (by decide)
    (hp.faceCol_ne (by decide)) (hq.faceCol_ne (by decide)) (by rw [hd]; decide) 0
  rw [ho] at hh
  norm_num at hh
  have hg : Gaps 1 (faceCol (dir 1 1) 81 P) := by intro i j _ _ hij; omega
  obtain ⟨z,hz,hv,hu⟩ := hg.order_at_zero (hp.faceCol_ne (by decide)) (by omega)
  have := Nat.le_of_dvd hv (h.outward.2.orders (by decide) (by decide) hp z)
  exact ⟨z,hz,by omega⟩

end Exterior
end J2.TwentyFour396
