module

public import J2.TwoFifty.Profile
public import J2.TwoTwentyFive.First.Input
public import J2.Poles.OuterClock
public import J2.Poles.Adjacent
public import J2.Poles.DoubleHeight
public import J2.Approx.TwoPoint
public import J2.Approx.Nonzero
public import J2.Poles.Outer
public import J2.Cluster.Forced
public import J2.Residue.Descend

/-! # The shifted octuple column and its exterior divisibilities -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {n : ℕ}

structure Pair (P Q : Plane K) (z J : K) : Prop where
  zn : z ≠ 0
  jn : J ≠ 0
  p : border P = X^16*(X+C z)^4
  q : border Q = X^40*(X+C z)^10
  source : localJac 20 50 P Q = MvPolynomial.C J*x K^66

structure Frame (P Q : Plane K) (z J : K) extends Pair P Q z J where
  low : Fold.Lower 16 P
  high : Fold.Lower 40 Q

theorem Pair.shift (h : Pair P Q z J) (hn : 0 < n) (b : K) :
    Pair (subst (x K) (shiftY n b) P) (subst (x K) (shiftY n b) Q) z J := by
  refine ⟨h.zn,h.jn,?_,?_,?_⟩
  · rw [border_subst,h.p]; simp [shiftY,hn.ne']
  · rw [border_subst,h.q]; simp [shiftY,hn.ne']
  · rw [localJac_subst_y,h.source]; simp [shiftY,x,y]

theorem Frame.shift (h : Frame P Q z J) (hn : 2 ≤ n) (b : K) :
    Frame (subst (x K) (shiftY n b) P) (subst (x K) (shiftY n b) Q) z J := by
  have hy := bound_shiftY (w := inward 6 5) (n := n) (by simp; omega) b
  exact ⟨h.toPair.shift (by omega) b,h.low.subst (bound_x _ _) hy,h.high.subst (bound_x _ _) hy⟩

namespace Pair
variable (h : Pair P Q z J)
include h

theorem swapped : localJac 50 20 Q P = MvPolynomial.C (-J)*x K^66 := by
  rw [localJac_swap,h.source,map_neg,neg_mul]

theorem degree : (border Q).natDegree = 50 := by
  rw [h.q,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero _))]
  simp

theorem monic : (border Q).Monic := by
  rw [h.q]
  exact (monic_X_pow _).mul ((monic_X_add_C _).pow _)

theorem vertex : idx 0 50 ∈ Q.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,← h.degree,coeff_natDegree,h.monic.leadingCoeff]
  exact one_ne_zero

theorem pn : P ≠ 0 := fun he => (Approx.origin_start h.p h.zn).ne (by rw [he,map_zero])

variable [CharZero K] [IsAlgClosed K]

theorem outer : Guides Q 50 P 20 20 ∧ Orders Q 50 20 4 := by
  have hp := (Approx.origin_start h.p h.zn).ne
  have hq := Approx.origin_start h.q h.zn
  have h₀ : (border Q).rootMultiplicity 0 = 40 := by rw [row_order_zero,hq.ord]
  have ht : Tall Q 50 4 (border Q) := ⟨by decide,by decide,layer_border rfl hq.ne _,
    not_full_of_order (z := 0) hq.ne (by omega) (by rw [h.degree]; omega),by rw [h.degree]; decide⟩
  exact ht.outer (layer_border rfl hp _) (neg_ne_zero.mpr h.jn) (by decide) h.swapped

theorem order {w : Weight} {A : ℤ} (hy : 0 < w 1) (hx : w 0 ≠ 0)
    (ha : w 0*50 < A) (ht : Top w Q A) (b : K) :
    25 ∣ (faceCol w A Q).rootMultiplicity b := by
  have hh := (h.outer.2 hy hx ha ht b).2
  norm_num at hh
  omega

end Pair

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q R z 50 2 5 40 10 5 1 10 4 8) :
    ∃ U V : Plane K, ∃ t J : K, Frame U V t J ∧ Level (dir 1 6) V 50 := by
  obtain ⟨_,_,_,f,_,w,g,hw,h₀,hw'⟩ := octuple (Or.inl rfl) h
  have ht := g.chart hw' (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced_grid (a := 6) (b := 5) ht.parent_index (grid_one _) (grid_one _)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  have hu := (g.translate w).shear (by decide : 0 < 1) (by decide) a
  have hf : f.comp (X+C w) = X^8*(X+C w)^2 := by
    rw [two_roots g.monic hw g.degree h₀ hw',mul_comp,pow_comp,pow_comp,
      sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  refine ⟨_,_,_,_,⟨⟨hw,hu.jn,?_,?_,hu.equation⟩,t.first,t.second⟩,hu.table.second⟩
  · rw [hu.first,hf,mul_pow,← pow_mul,← pow_mul]
  · rw [hu.second,hf,mul_pow,← pow_mul,← pow_mul]

end J2.TwoFifty.Fifth
