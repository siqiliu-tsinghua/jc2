module

public import J2.ExtraTwentyThree.Slopes
public import J2.ThreeEightyFour.Table
public import J2.HorizontalStep.Filter

/-! # Bounds at the remaining horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.High384
open Polynomial Poles Residue
open scoped Classical

open Sieve Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R G T H U V : Plane K} {A f g : K[X]} {z w J a b t : K}
    {D M k i j m n q l d N : ℕ} {L : ℕ → K[X]}
variable {p : ℕ}

theorem other (g : Routed P Q H z 2 3 96 32 M 32 3 1 D 2 k ⟨M,d,[]⟩)
    (hc : (M = 88 ∧ D = 8) ∨ (M = 80 ∧ D = 16)) (h : Horizontal P Q T 2 3 96 32) (ht : t ≠ 0) :
    (row T).rootMultiplicity t ≤ 8 := by
  have hh := Cover.two_orders h.ne ht
  rw [h.order_zero g.centered,h.degree] at hh
  change (row T).rootMultiplicity t + M ≤ 96 at hh
  rcases hc with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · omega
  have hm := h.mem_rows g.centered g.toBranch (show 32 < 80 by decide) (lo := 384) (hi := 384)
    (by decide) (by decide)
  have hv : HorizontalStep.rows (afterNine 384 384) 2 3 96 32 80 (denominator 16 2) =
      [[80,8,8]] := by rw [to384]; decide +kernel
  change masses (row T) ∈ HorizontalStep.rows _ _ _ _ _ 80 _ at hm
  rw [hv,List.mem_singleton] at hm
  by_contra! hn
  have hu := (masses_mem (row T)).mpr
    ⟨t,(GD.root_mem h.ne).mpr (by omega : 0 < (row T).rootMultiplicity t),rfl⟩
  simp [hm] at hu
  omega

theorem cases8 : (List.range 8).all (fun p => (List.range 32).all fun q =>
    let l := (8-p).gcd (32-q)
    !ExtraTwentyThree.choices 4 8 32 p q || decide ((8-p)/l=1 ∧
      ((32-q)/l=3 ∨ ((32-q)/l=2 ∧ q=16 ∧ l=8)))) = true := by
  decide +kernel

theorem slopes (g : Branch P Q H z 128 2 3 M 32 3 1 D 2 k) (hD : D = 8 ∨ D = 16)
    (h : Horizontal P Q T 2 3 96 32) (e : Segment (translateX t P) 2 8 32 p q i j l) :
    i = 1 ∧ (j = 3 ∨ (j = 2 ∧ q = 16 ∧ l = 8)) := by
  have hw := h.translate t
  obtain ⟨hd,hd'⟩ := HorizontalStep.coordinates g h.toNormal e (by decide)
  have hd : 4 ∣ p := dvd_trans (by rcases hD with rfl|rfl <;> decide) hd
  have hd' : 4 ∣ q := dvd_trans (by rcases hD with rfl|rfl <;> decide) hd'
  obtain ⟨hj,hl,hl',_,h₁,h₂⟩ := e.negative_data hw.minimal hw.data (by decide)
  obtain ⟨he,he',he''⟩ := e.primitive_pair
  have hc : ExtraTwentyThree.choices 4 8 32 p q = true := by
    unfold ExtraTwentyThree.choices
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

theorem light (g : Branch P Q H z 128 2 3 M 32 3 1 D 2 k) (hD : D = 8 ∨ D = 16)
    (h : Horizontal P Q T 2 3 96 32) (ht : (row T).rootMultiplicity t = 8)
    (ha : a ≠ 0) :
    let U := translateX t (MvPolynomial.C a*P)
    Bound (dir (-3) 1) U 16 ∨
      (Bound (dir (-2) 1) U 32 ∧ ∀ w : K,
        let k := (border (reindex (dir (-2) 1) 32 1 U)).rootMultiplicity w
        k ≤ 32 ∧ (k = 32 → w = 0)) := by
  have hw := h.translate t
  obtain ⟨_,_,hh⟩ := Opposite.first_slope hw.minimal hw.data.left_pos
    (by rw [ht]; decide : 0 < (row T).rootMultiplicity t)
    (hw.minimal.horizontal hw.left) (h.bottom t)
  obtain ⟨i,j,hij,hs⟩ := Opposite.primitive hh
  rw [ht] at hs
  obtain ⟨p,q,l,e⟩ := hs.segment hij hw.minimal hw.data
  obtain ⟨rfl,hr⟩ := slopes g hD h e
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
  have hb : Bound (mixed 1 2) (MvPolynomial.C a * translateX t P) 32 := e.top.bound.C_mul a
  refine ⟨hb,fun w => ?_⟩
  obtain ⟨L,ho,hl⟩ := e.column_orbits
  rw [hb.border_reindex,face_C_mul]
  change (col (MvPolynomial.C a * face (mixed 1 2) 32 (translateX t P))).rootMultiplicity w ≤ 32 ∧
    ((col (MvPolynomial.C a * face (mixed 1 2) 32 (translateX t P))).rootMultiplicity w = 32 → w = 0)
  rw [map_mul,col_C]
  have hn : Orbits (col (face (mixed 1 2) 32 (translateX t P))) L 2 32 := ho
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn.full_ne),rootMultiplicity_C,zero_add]
  by_cases hz : w = 0
  · rw [hz,hn.order_zero]; simp
  rw [hn.order hz]
  have hv := order_le_degree L (w^2)
  omega

end J2.High384
