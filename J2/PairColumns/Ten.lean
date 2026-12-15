module

public import J2.PairColumns.Combine
public import J2.UnitGap.End
public import J2.RationalMoment.Moments

/-! # The two equal horizontal roots and the first three rational moments -/

@[expose] public section
noncomputable section
namespace J2.PairColumns
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V H T R : Plane K} {z J : K} {f A : K[X]}
    {r s g M B u v D c k m e N i j : ℕ}

/-- A horizontal root with its full column of degree ten. -/
structure Point (P Q U V : Plane K) (z : K) (f : K[X]) (J : K) : Prop
    extends Face 2 3 5 4 10 U V f J where
  simple : f.rootMultiplicity 0 = 1
  small : ∀ t, f.rootMultiplicity t ≤ 3
  marked : ∃ t, 2 ≤ f.rootMultiplicity t
  expansion : Series (translateX z P) (translateX z Q) U V 20 5 1 10

variable [CharZero K] [IsAlgClosed K]

theorem point {path : Sieve.Route} (z : K)
    (h : Routed (translateX z P) (translateX z Q) H J 2 3 90 10 45 10 5 1 5 4 k path)
    (hk : k = 2 ∨ k = 3) : ∃ U V f a, Point P Q U V z f a := by
  obtain ⟨hs,ht,ho⟩ := UnitGap.small h hk
  obtain ⟨U,V,a,hf,he⟩ := series h.toBranch (h.minimal.horizontal h.centered.left)
    (by decide) (e := 10) rfl
  exact ⟨_,_,_,_,hf,hs,ht,⟨J^5,by rw [ho]; omega⟩,he⟩

theorem Point.no_triples (h : Point P Q U V z f J)
    (hr : NullResidue P (y K^0*Q) 20) (hp : slice P 20 ≠ 0) :
    ∀ t, f.rootMultiplicity t ≤ 2 := by
  intro t
  by_contra! he
  have hw : PowerMoments f 3 7 1 := by
    apply h.five_three_of_tests (by decide) h.small
    intro j hj
    rw [show j = 0 by omega]
    exact tests h.expansion hr (by decide) hp (by decide)
  apply UnitGap.no_triples h.monic h.degree h.simple h.small h.clock hw
  exact ⟨t,(mem_group (by decide : 0 < 3)).mpr (by have := h.small t; omega)⟩

theorem Point.exclude (h : Point P Q U V z f J)
    (hr : Below P Q 20 3) (hp : slice P 20 ≠ 0) : False := by
  have ht := h.no_triples (hr.monomial (by decide)) hp
  have hw := h.five_two_of_tests (by decide) ht (l := 3)
    (fun _ hj => tests h.expansion (hr.monomial hj) (by decide) hp (by decide))
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨t,hm⟩ := h.marked
  exact hw.no_doubles h.monic hS (by decide) (by rw [h.degree]; decide) h.simple ht
    ⟨t,(mem_group (by decide : 0 < 2)).mpr (le_antisymm (ht _) hm)⟩

theorem impossible (h : Horizontal P Q T 2 3 90 10)
    (hc : ∀ t, 0 < (row T).rootMultiplicity t →
      (row T).rootMultiplicity t = 45 ∧ ∃ U V f a, Point P Q U V t f a) : False := by
  have hp : slice P 20 ≠ 0 := h.top_orders.1
  have hs : NullResidue P (y K^0*Q) 20 := by
    refine vanish h Below.start (k := 9) (by decide) (by decide)
      (n := 45) (p := 4) (by decide) ?_
    intro t ht A R hr hd hn
    obtain ⟨he,U,V,f,a,q⟩ := hc t ht
    have hx := cost q.expansion hr (by decide) hd hn (i := 6) (N := 128) (by decide)
      (fun hT => q.five_delay (by decide) (.inl ⟨rfl,q.small⟩) hT)
    rw [he]
    norm_num at hx ⊢
    omega
  have hz (j : ℕ) (hj : j ≤ 3) : Below P Q 20 j := by
    induction j with
    | zero => exact Below.start
    | succ j ih =>
      have hb : Below P Q 20 j := ih (by omega)
      apply Below.succ hb
      refine vanish h hb (k := 9) (by decide) (by decide)
        (n := 45) (p := 3+5*j) (by omega) ?_
      intro t ht A R hr hd hn
      obtain ⟨he,U,V,f,a,q⟩ := hc t ht
      have hx := cost q.expansion hr (by decide) hd hn (i := 7) (N := 128) (by decide)
        (fun hT => q.five_delay (by decide) (.inr ⟨rfl,q.no_triples hs hp⟩) hT)
      rw [he]
      norm_num at hx ⊢
      omega
  obtain ⟨t,ht⟩ := h.heavy
  obtain ⟨_,_,_,_,_,hu⟩ := hc t (by omega)
  exact hu.exclude (hz 3 le_rfl) hp

end J2.PairColumns
