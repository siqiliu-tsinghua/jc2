module

public import J2.TwentyFour396.Frame
public import J2.TwentyFour396.Forward
public import J2.Poles.Outward
public import J2.Poles.ReverseFace
public import J2.Residue.Sharp
import J2.Residue.Directional
import J2.Approx.Nonzero

/-! # A reverse centre of order at least seventy-two -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U W : Plane K} {f L : K[X]} {z J : K} {m : ℕ}

def slide (r : K) := subst (x K) (shiftY 1 r)

theorem far_slide {d : ℤ} (h : Bound (dir 1 1) P d) (r : K) :
    Bound (dir 1 1) (slide r P) d :=
  h.subst (bound_x K _) (bound_shiftY (by decide) _)

theorem reverse_slide {d : ℤ} (h : Bound (dir 1 1) P d) (r : K) :
    reindex (dir 1 1) d 1 (slide r P) = center r (reindex (dir 1 1) d 1 P) := by
  simpa [slide,shiftY,center] using h.reverse_shift (m := 1) (n := 0) (by decide) r

variable [CharZero K] [IsAlgClosed K]

theorem swapped (g : Face 3 4 9 2 27 P Q f J) (hz : f.rootMultiplicity z = 24) :
    Outward Q 36 P 27 27 ∧ RightOrders Q 108 36 := by
  have e : localJac 36 27 Q P = MvPolynomial.C (-J)*x K^61 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg g.equation
  have ht : Tall Q 36 2 (f^4) := by
    refine ⟨by decide,by decide,layer_border g.second (pow_ne_zero _ g.monic.ne_zero) _,
      not_full_of_order (pow_ne_zero 4 g.monic.ne_zero) (z := z) ?_ ?_,?_⟩
    · rw [order_pow g.monic.ne_zero,hz]; decide
    · rw [order_pow g.monic.ne_zero,hz,natDegree_pow,g.degree]; decide
    · rw [natDegree_pow,g.degree]; decide
  obtain ⟨ho,hr⟩ := ht.right_orders (layer_border g.first (pow_ne_zero _ g.monic.ne_zero) _)
    (neg_ne_zero.mpr g.jn) (by decide) e
  refine ⟨ho,by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,g.second,← show (f^4).natDegree = 108 by rw [natDegree_pow,g.degree],
      coeff_natDegree,(g.monic.pow 4).leadingCoeff]
    exact one_ne_zero
  intro w A hw ha hp t
  obtain ⟨h₁,h₂⟩ := hr hw ha hp t
  omega

/-- A contribution at index 37 after inverting the two original polynomials. -/
def Back (Q : Plane K) (m : ℕ) : Prop :=
  ∃ R U W : Plane K, Piece (invert 1 108 Q) R U W m 512 ∧ border U = X^m ∧
    entry W 37 (m-1) ≠ 0 ∧ PowerSource (invert 1 108 Q) R 72 108 (-1)

theorem Stage.backward (h : Stage P Q H f L J z) (hp : Box P 3) (hq : Box Q 4) :
    ∃ r : K, ∃ m : ℕ, (m = 72 ∨ m = 108) ∧ Back (slide r Q) m := by
  have hu : Bound (dir 1 1) P (↑(81:ℕ)*(1:ℤ)) := hp.far
  have hv : Bound (dir 1 1) Q (↑(108:ℕ)*(1:ℤ)) := hq.far
  have hm : MonicY Q 108 := by
    refine ⟨hv.axis_of_level (by decide),?_⟩
    rw [hv.slice_corner,h.second,← show (f^4).natDegree = 108 by rw [natDegree_pow,h.degree],
      coeff_natDegree,(h.monic.pow 4).leadingCoeff,map_one]
  obtain ⟨R,t⟩ := table hm (by decide) (by decide : 0 < 1) hv
    (show Bound (dir 1 1) (P^2) (↑(162:ℕ)*(1:ℤ)) from hu.pow 2)
  have hn : entry R 18 (108-1) ≠ 0 := fun he => h.forward ⟨_,_,t.forward 1024,he⟩
  have hr := t.reverse_entry (u := 37) (i := 18) (j := 108-1) rfl
  obtain ⟨r,m,U,W,h₁,h₂,hm',hw,he,hn'⟩ :=
    (t.reverse 512).pole (by decide) (by decide) (hr.trans_ne hn)
  have hs : PowerSource (invert 1 108 Q) (invert 1 162 (P^2)) 72 108 (-1) := by
    have hs := h.toFace.source.swap.dir_change (by decide) hv hu (by decide) (by decide)
    rw [show invert 1 162 (P^2) = (invert 1 81 P)^2 from hu.reindex_pow 1 2]
    exact hs.power 2
  have ht := hw.power_weight h₁ he (by decide) hn' (hs.centered r) (by simp)
  have htop := top_of_mem hv (swapped h.toFace h.site).2.vertex (by norm_num [wt_idx])
  change (border (reindex (dir 1 1) (↑(108:ℕ)*(1:ℤ)) 1 Q)).rootMultiplicity r = m at hm'
  rw [hv.border_reindex] at hm'
  have hd := (swapped h.toFace h.site).2.orders (by decide) (by decide) htop r
  unfold faceCol at hd
  rw [hm'] at hd
  refine ⟨r,m,by omega,center r (invert 1 162 (P^2)),U,W,?_⟩
  simp only [invert,Nat.cast_one,reverse_slide hv]
  exact ⟨hw,he,hn',hs.centered r⟩

end J2.TwentyFour396
