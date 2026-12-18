module

public import J2.Small360.Cells

/-! # Two sharp determinant orders on the degree twenty column -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Twenty345 Minors RationalMinors

variable (h : Face 2 3 5 4 20 P Q f J) (ht : ∀ t, f.rootMultiplicity t ≤ 3)
  (hv : Minors.Table P Q B 40 128 9 M) (hb : border B = border P)
  (hc : Cap 40 190 5 5 128 9 M)
include h ht hv hb

theorem peak (hn : 2*(group f 3).card+(group f 2).card = n+1) (hs : n ≤ 9) :
    Sharp (principal M (n+1)).det (15*(group f 3).card+7*(group f 2).card) := by
  obtain ⟨α,hα⟩ := marks_of_face h ht
  have hd : Disjoint (group f 3) (group f 2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_group (by decide : 0 < 3)] at hx
    rw [mem_group (by decide : 0 < 2)] at hy
    omega
  have hh := Finset.card_union_of_disjoint hd
  have ht' : Minors.Table P Q B 40 128 n M := fun j hj => hv j (by omega)
  have he := hα.sharp_face h hb (show (group f 3 ∪ group f 2).card+(group f 3).card =
    n+1 by omega) ht'
  rwa [hh,Nat.add_sub_cancel_left] at he

include hc
theorem four (h₄ : (group f 3).card = 4) : 2 ≤ (group f 2).card := by
  by_contra! hh
  rcases (show (group f 2).card = 0 ∨ (group f 2).card = 1 by omega) with hd|hd
  · have hp := peak h ht hv hb (n := 7) (by omega) (by decide)
    rw [h₄,hd] at hp
    exact hp.2 (hc (by decide) (by decide) (by decide) (n := 300) (by decide) (by decide) hp.1)
  have hp := peak h ht hv hb (n := 8) (by omega) (by decide)
  rw [h₄,hd] at hp
  exact hp.2 (hc (by decide) (by decide) (by decide) (n := 383) (by decide) (by decide) hp.1)

theorem peaks (hz : f.rootMultiplicity 0 = 1) (ha : ∃ t, 2 ≤ f.rootMultiplicity t) :
    Sharp (principal M 4).det 24 ∧ Sharp (principal M 10).det 75 := by
  have hl := delay h (by decide) ht hv (i := 6) (by decide) (.inl le_rfl)
  have hr := tests hc hl (k := 3) (by decide) (by
    intro k hk hk'; interval_cases k <;> decide)
  have laws : PowerMoments f 3 7 3 := h.five_three_of_tests (by decide) ht (holes hv hr (by decide))
  have hn : (group f 3).Nonempty := by
    by_contra hn
    have h₂ (t : K) : f.rootMultiplicity t ≤ 2 := by
      have := ht t
      by_contra! hh
      exact hn ⟨t,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
    have hd := delay h (by decide) ht hv (i := 7) le_rfl (.inr h₂)
    have he := tests hc hd (k := 7) (by decide) (by
      intro k hk hk'; interval_cases k <;> decide)
    have hh : PowerMoments f 2 3 7 :=
      h.five_two_of_tests (by decide) h₂ (holes hv he (by decide))
    obtain ⟨t,hu⟩ := ha
    obtain ⟨S,hS⟩ := h.clock
    exact hh.no_doubles h.monic hS (by decide) (by rw [h.degree]; decide) hz h₂
      ⟨t,(mem_group (by decide : 0 < 2)).mpr (le_antisymm (h₂ t) hu)⟩
  have h₄ := laws.count (by decide) hn
  have hfour := four h ht hv hb hc
  obtain ⟨s,m,u,c,A,hA,_⟩ := column_of_moments h hz ht le_rfl laws h₄
  have hs := hA.remaining_of_four hfour
  have h₃ : (group f 3).card = 5 := by rw [← hA.roots]; exact hs.triples
  have h₂ : (group f 2).card = 0 := by rw [← hA.doubles]; exact hs.doubles
  constructor
  · apply anti (M := M) (k := 3) (i := 6) (fun j hj => hl j (by omega)) hr
    intro he
    have h₀ : ∀ j < 4, (M j).coeff 6 = 0 := by
      intro j hj
      rcases (show j < 3 ∨ j = 3 by omega) with hh|rfl
      · exact hr j hh
      exact he
    have hm : PowerMoments f 3 7 4 :=
      h.five_three_of_tests (by decide) ht (holes hv h₀ (by decide))
    obtain ⟨s',m',u',c',A',hw,hv'⟩ := column_of_moments h hz ht (by decide) hm h₄
    have := hw.linear (hw.remaining_of_four hfour)
    omega
  have hp := peak h ht hv hb (n := 9) (by omega) le_rfl
  rw [h₃,h₂] at hp
  exact hp

end J2.Small360
