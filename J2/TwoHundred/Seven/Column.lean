module

public import J2.Cover.Full
public import J2.Poles.TripleHeight
public import J2.Poles.Translate
public import J2.Poles.Three
public import J2.Trace.Center

/-! # The two conjugate sevenfold centers above the (35,15) edge -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H : Plane K} {J a z : K}
  {f : Polynomial K} {w : Weight}

structure Column (P Q R : Plane K) (f : Polynomial K) (a J : K) : Prop extends
    Poles.Data 3 4 5 3 15 7 P Q R f J where
  nz : a ≠ 0
  origin : f.rootMultiplicity 0 = 1
  plus : f.rootMultiplicity a = 7
  minus : f.rootMultiplicity (-a) = 7
  parityP : Congruent P 2 45
  parityQ : Congruent Q 2 60
  leftBound : Bound (inward 5 1) P (-15)
  rightBound : Bound (inward 5 1) Q (-20)

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 50 3 4 35 15 5 2 5 3 7) :
    ∃ (U V R : Plane K) (f : Polynomial K) (a J : K), Column U V R f a J := by
  obtain ⟨b,d,R,J,hd⟩ := Cover.full_coordinates h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have h₀ := Cover.positive_zero h
  exact ⟨_,_,R,_,a,J,hd,ha,by omega,ho _ rfl,ho _ (neg_sq a),
    Cover.scaled (Cover.parity (by decide) h.leading_left.bound) b,
    Cover.scaled (Cover.parity (by decide) h.leading_right.bound) d,
    Cover.original_bound h.leading_left.bound b,Cover.original_bound h.leading_right.bound d⟩

namespace Column
variable (h : Column P Q R f a J)
include h

omit [IsAlgClosed K] in
theorem boundary : f = X*(X^2-C (a^2))^7 := by
  rw [three_exact h.monic h.degree h.nz (neg_ne_zero.mpr h.nz)
    (neg_ne_self.mpr h.nz).symm h.origin h.plus h.minus,map_neg,map_pow,pow_one]
  ring

theorem tie (hz : f.rootMultiplicity z = 7) :
    Tie (center z P) (center z Q) 3 4 7 2 3 := by
  have g := h.chart hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  exact t

omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall P 15 3 (f^3) := by
  have hn := pow_ne_zero 3 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.origin]; decide
  · rw [order_pow h.monic.ne_zero,h.origin,natDegree_pow,h.degree]; decide
  · rw [natDegree_pow,h.degree]; decide

omit [CharZero K] [IsAlgClosed K] in
theorem vertex : idx 0 45 ∈ P.support := by
  have hv := h.table.monic.border_top
  rw [border_coeff] at hv
  exact MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero)

theorem sector : Sector P 45 15 := by
  refine ⟨by decide,rfl,h.vertex,?_⟩
  intro w A hy hx hd ht z
  have hg := h.tall.outer (layer_border h.second (pow_ne_zero 4 h.monic.ne_zero) 20)
    h.jn (by decide) h.equation
  have hh := hg.2 hy hx hd ht z
  omega

theorem guide (hp : Level (dir 1 1) P 45) : Level (dir 1 1) Q 60 := by
  have hg := h.tall.outer (layer_border h.second (pow_ne_zero 4 h.monic.ne_zero) 20)
    h.jn (by decide) h.equation
  obtain ⟨b,hb⟩ := top_exists (dir 1 1)
    (show Q ≠ 0 from fun hz => (pow_ne_zero 4 h.monic.ne_zero)
      (by rw [← h.second,hz,map_zero]))
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have he := hg.1 (by decide) (by decide) ht hb
  rw [dir_zero,dir_one] at he
  apply hb.bound.mono
  rw [dir_one]
  omega

end Column
end J2.TwoHundred.Seven
