module

public import J2.HorizontalStep.Negative
public import J2.RationalMoment.Segment

/-! # The transferred step four leaves two possible slopes for mass eight -/

@[expose] public section
noncomputable section
namespace J2.ExtraTwentyThree
open Polynomial

variable {K : Type*} [Field K] {P Q B R G T : Plane K}
    {A f g : K[X]} {z w J a b : K} {i j m n : ℕ} {M : ℕ → K[X]}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]
variable {H : Plane K} {t : K}
    {p q l : ℕ}

open Sieve

def choices (d n b : ℕ) (p q : ℕ) : Bool :=
  decide (d ∣ p) &&
    let l := (n-p).gcd (b-q)
    let i := (n-p)/l
    let j := (b-q)/l
    let w := i*b-j*n
    decide (d ∣ q ∧ p < q ∧ i < j ∧ i ≤ w ∧ w+n < b) &&
      (decide (w ∣ q-p) || someUpTo l fun a => decide (0 < a ∧ w ∣ (j-i)*a)) &&
      incoming n p q j i



theorem cases8 : (List.range 8).all (fun p => (List.range 28).all fun q =>
    let l := (8-p).gcd (28-q)
    !choices 4 8 28 p q || decide ((8-p)/l=1 ∧
      ((28-q)/l=3 ∨ ((28-q)/l=2 ∧ q=12 ∧ l=8)))) = true := by
  decide +kernel

theorem slopes (g : Branch P Q H z 112 2 3 76 28 3 1 8 2 23)
    (h : Horizontal P Q T 2 3 84 28) (e : Segment (translateX t P) 2 8 28 p q i j l) :
    i = 1 ∧ (j = 3 ∨ (j = 2 ∧ q = 12 ∧ l = 8)) := by
  have hw := h.translate t
  obtain ⟨hd,hd'⟩ := HorizontalStep.coordinates g h.toNormal e (by decide)
  obtain ⟨hj,hl,hl',_,h₁,h₂⟩ := e.negative_data hw.minimal hw.data (by decide)
  obtain ⟨he,he',he''⟩ := e.primitive_pair
  have hc : choices 4 8 28 p q = true := by
    unfold choices
    dsimp only
    rw [he,he',he'',Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨decide_eq_true hd,⟨decide_eq_true ⟨hd',h₁,hj,hl,hl'⟩,?_⟩,?_⟩
    · rw [Bool.or_eq_true]
      rcases h₂ with h₃|⟨a,ha,h₃⟩
      · exact .inl (decide_eq_true h₃)
      exact .inr (someUpTo_of ha (decide_eq_true h₃))
    by_cases hp : 0 < p
    · obtain ⟨_,_,hu,ht,hs⟩ := e.previous hw.minimal hw.data.left_pos hp
      exact ht.incoming hu hw.minimal hw.data h₁ hs e.left.le
    rw [show p = 0 by omega]
    exact incoming_zero (by omega) _ _ _
  have hh := List.all_eq_true.mp (List.all_eq_true.mp cases8 p (List.mem_range.mpr e.left))
    q (List.mem_range.mpr e.low)
  dsimp only at hh
  rw [he,he',he''] at hh
  simpa only [hc,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hh

theorem light (g : Branch P Q H z 112 2 3 76 28 3 1 8 2 23)
    (h : Horizontal P Q T 2 3 84 28) (ht : (row T).rootMultiplicity t = 8)
    (ha : a ≠ 0) :
    let U := translateX t (MvPolynomial.C a*P)
    Bound (dir (-3) 1) U 8 ∨
      (Bound (dir (-2) 1) U 24 ∧ ∀ w : K,
        let k := (border (reindex (dir (-2) 1) 24 1 U)).rootMultiplicity w
        k ≤ 24 ∧ (k = 24 → w = 0)) := by
  have hw := h.translate t
  obtain ⟨_,_,hh⟩ := Opposite.first_slope hw.minimal hw.data.left_pos
    (by rw [ht]; decide : 0 < (row T).rootMultiplicity t)
    (hw.minimal.horizontal hw.left) (h.bottom t)
  obtain ⟨i,j,hij,hs⟩ := Opposite.primitive hh
  rw [ht] at hs
  obtain ⟨p,q,l,e⟩ := hs.segment hij hw.minimal hw.data
  obtain ⟨rfl,hr⟩ := slopes g h e
  dsimp only
  rw [map_mul,show translateX t (MvPolynomial.C a) = MvPolynomial.C a from subst_C _ _ _]
  rcases hr with rfl|⟨rfl,rfl,rfl⟩
  · left
    have he : mixed 1 3 = dir (-3) 1 := by funext i; fin_cases i <;> simp
    rw [← he]
    exact e.top.bound.C_mul a
  right
  have he : mixed 1 2 = dir (-2) 1 := by funext i; fin_cases i <;> simp
  rw [← he]
  have hb : Bound (mixed 1 2) (MvPolynomial.C a * translateX t P) 24 := e.top.bound.C_mul a
  refine ⟨hb,fun w => ?_⟩
  obtain ⟨L,ho,hl⟩ := e.column_orbits
  rw [hb.border_reindex,face_C_mul]
  change (col (MvPolynomial.C a * face (mixed 1 2) 24 (translateX t P))).rootMultiplicity w ≤ 24 ∧
    ((col (MvPolynomial.C a * face (mixed 1 2) 24 (translateX t P))).rootMultiplicity w = 24 → w = 0)
  rw [map_mul,col_C]
  have hn : Orbits (col (face (mixed 1 2) 24 (translateX t P))) L 2 24 := ho
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn.full_ne),rootMultiplicity_C,zero_add]
  by_cases hz : w = 0
  · rw [hz,hn.order_zero]; simp
  rw [hn.order hz]
  have hv := order_le_degree L (w^2)
  omega

end J2.ExtraTwentyThree
