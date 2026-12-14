module

public import J2.Cover.Masses
public import J2.Poles.DoubleHeight
public import J2.Poles.Translate
public import J2.Poles.Three
public import J2.Trace.Center

/-! # The conjugate ninefold poles on the (60,25) edge -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H : Plane K} {J a z : K}
  {f : Polynomial K} {w : Weight}

structure Column (P Q R : Plane K) (f : Polynomial K) (a J : K) : Prop extends
    Poles.Data 2 3 5 3 25 7 P Q R f J where
  nz : a ≠ 0
  origin : f.rootMultiplicity 0 = 1
  plus : f.rootMultiplicity a = 9
  minus : f.rootMultiplicity (-a) = 9
  light : ∀ t : K, t ≠ a → t ≠ -a → f.rootMultiplicity t ≤ 1
  parityP : Congruent P 2 50
  parityQ : Congruent Q 2 75
  leftBound : Bound (inward 5 1) P (-10)
  rightBound : Bound (inward 5 1) Q (-15)

variable [CharZero K] [IsAlgClosed K]

theorem input (h : Branch P Q H z 85 2 3 60 25 5 2 5 3 9) :
    ∃ (U V R : Plane K) (f : Polynomial K) (a J : K), Column U V R f a J := by
  obtain ⟨b,d,R,J,hd⟩ := Cover.full_coordinates h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  have h₀ := Cover.positive_zero h
  refine ⟨_,_,R,_,a,J,hd,ha,by omega,ho _ rfl,ho _ (neg_sq a),?_,
    Cover.scaled (Cover.parity (by decide) h.leading_left.bound) b,
    Cover.scaled (Cover.parity (by decide) h.leading_right.bound) d,
    Cover.original_bound h.leading_left.bound b,Cover.original_bound h.leading_right.bound d⟩

  intro t ht hn
  by_cases h₁ : t = 0
  · subst t; omega
  have hh := hl t h₁ (mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨ht,hn⟩))
  obtain ⟨F,κ,hp,hz⟩ := h.positions
  have hh' := h.column_positions hp
  rw [hh'.order h₁] at hh ⊢
  have hm : ∀ v ∈ (Sieve.Edge.mk 60 25 5 2 5 3 9).corners 2 3,
      ∀ i ∈ v.2, i ≤ 1 ∨ i = 9 := by decide +kernel
  by_cases he : F.rootMultiplicity (t^2) = 0
  · omega
  have := hm _ (h.corners hp hz) _ ((Opposite.masses_mem F).mpr
    ⟨t^2,(GD.root_mem hh'.ne).mpr (by omega),rfl⟩)
  omega

namespace Column
variable (h : Column P Q R f a J)
include h

theorem tie (hz : f.rootMultiplicity z = 9) :
    Tie (center z P) (center z Q) 2 3 9 1 2 := by
  have g := h.chart hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  exact t

omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall P 10 3 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.origin]; decide
  · rw [order_pow h.monic.ne_zero,h.origin,natDegree_pow,h.degree]; decide
  · rw [natDegree_pow,h.degree]; decide

omit [CharZero K] [IsAlgClosed K] in
theorem vertex : idx 0 50 ∈ P.support := by
  have hv := h.table.monic.border_top
  rw [border_coeff] at hv
  exact MvPolynomial.mem_support_iff.mpr (hv.trans_ne one_ne_zero)

theorem sector : OuterOrders P 50 10 := by
  refine ⟨by decide,h.vertex,?_⟩
  intro w A hy hx hd ht z
  have hg := h.tall.outer (layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 15)
    h.jn (by decide) h.equation
  have hh := hg.2 hy hx hd ht z
  omega

theorem guide (hp : Level (dir 1 1) P 50) : Level (dir 1 1) Q 75 := by
  have hg := h.tall.outer (layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 15)
    h.jn (by decide) h.equation
  obtain ⟨b,hb⟩ := top_exists (dir 1 1)
    (show Q ≠ 0 from fun hz => (pow_ne_zero 3 h.monic.ne_zero)
      (by rw [← h.second,hz,map_zero]))
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have he := hg.1 (by decide) (by decide) ht hb
  rw [dir_zero,dir_one] at he
  apply hb.bound.mono
  rw [dir_one]
  omega

end Column

end J2.TwoFiftyFive.Nine
