module

public import J2.Transfer.Size

/-! # The open sector after a mixed edge -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P T U : Plane K} {ω w v : Weight}
  {A B D a b x y u t : ℤ}

/-- The open half-plane beyond the original edge, including negative weight sums. -/
structure After (ω v : Weight) : Prop where
  det : 0 < ω 1*v 0-ω 0*v 1

/-- First rotate as far as (1, −1). Beyond it the sum is nonpositive
and the first weight is positive. -/
def Beyond (ω v : Weight) : Prop := After ω v ∨ 0 < v 0 ∧ v 0+v 1 ≤ 0

/-- The point below the diagonal gives strictness. Positive weights on the
whole sector follow from the axis terms of a non-invertible pair. -/
structure Anchor (ω : Weight) (P : Plane K) (A : ℤ) : Prop where
  top : Top ω P A
  pos : 0 < A
  sum : 0 < ω 0 + ω 1
  positive : ∀ {v a}, Beyond ω v → Bound v P a → 0 < a
  point : ∃ m ∈ (face ω A P).support, m 1 < m 0

theorem After.mix (h : After ω v)
    (hd : 0 ≤ ω 1*w 0-ω 0*w 1) (hu : 0 < u) (ht : 0 < t) :
    After ω (blend w v u t) := by
  constructor
  unfold blend
  linear_combination mul_nonneg hu.le hd + mul_pos ht h.det

theorem Anchor.strict (h : Anchor ω P A) (hv : Beyond ω v) (hp : Bound v P a) :
    A*(v 0+v 1) < (ω 0+ω 1)*a := by
  have ha := h.positive hv hp
  rcases hv with hv|hv
  case inr => exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h.pos.le hv.2) (mul_pos h.sum ha)
  obtain ⟨m,hm,hlt⟩ := h.point
  obtain ⟨hm',he⟩ := mem_face_iff.mp hm
  have h₁ := mul_pos (show 0 < (m 0:ℤ)-m 1 by omega) hv.det
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hp _ hm') h.sum.le)
  rw [← he,wt_pair,wt_pair]
  linear_combination h₁

/-- The leading part of T has the same relative weight as at the
initial edge and commutes with the leading part of P. -/
def Tracks (ω : Weight) (P : Plane K) (A : ℤ) (T : Plane K) (B : ℤ) : Prop :=
  ∀ ⦃w : Weight⦄ ⦃x y : ℤ⦄, Beyond ω w → Top w P x → Top w T y →
    A*y = B*x ∧ jac (face w x P) (face w y T) = 0

theorem tracks_C {c : K} (hc : c ≠ 0) : Tracks ω P A (C c) 0 := by
  intro w x y _ _ ht
  rw [ht.unique (top_C w hc),(isWeightedHomogeneous_C w c).weightedHomogeneousComponent_same]
  simp

theorem Tracks.mul (h : Tracks ω P A T B) (k : Tracks ω P A U D) :
    Tracks ω P A (T*U) (B+D) := by
  intro w x y hw hp ht
  obtain ⟨s,hs⟩ := top_exists w (left_ne_zero_of_mul ht.nonzero)
  obtain ⟨t,ht'⟩ := top_exists w (right_ne_zero_of_mul ht.nonzero)
  obtain ⟨h₁,h₂⟩ := h hw hp hs
  obtain ⟨h₃,h₄⟩ := k hw hp ht'
  rw [ht.unique (hs.mul ht'),hs.bound.face_mul ht'.bound,jac_mul_right,h₂,h₄]
  exact ⟨by rw [mul_add,add_mul,h₁,h₃],by simp⟩

theorem Tracks.pow (h : Tracks ω P A T B) (n : ℕ) : Tracks ω P A (T^n) (n*B) := by
  induction n with
  | zero =>
    simpa only [map_one,pow_zero,Nat.cast_zero,zero_mul] using (tracks_C (P := P) (ω := ω) (A := A) (one_ne_zero : (1:K) ≠ 0))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem Tracks.scale (h : Tracks ω P A T B) {c : K} (hc : c ≠ 0) :
    Tracks ω P A (C c*T) B := by
  simpa only [zero_add] using (tracks_C hc).mul h

theorem Tracks.measure [CharZero K] {μ : Plane K → ℤ} (h : Tracks ω P A T B)
    (h₀ : Anchor ω P A) (hm : Scales μ) (hw : Beyond ω w) (hp : Top w P x) (ht : Top w T y) :
    A*μ (face w y T) = B*μ (face w x P) :=
  Scales.ratio hm hp ht (h₀.positive hw hp.bound) (h hw hp ht).2 (h hw hp ht).1

end J2
