module

public import J2.ThreeNinetyEight.ElevenSingular

/-! # The seventh and twelfth principal minors at a four-point orbit -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

omit [CharZero K] [IsAlgClosed K]

theorem Input.seven (s : Input P Q B f J M) (hg : Rank G 4)
    (he : Early P Q G 2) (hk : Skew P Q G)
    (h₀ : ∀ j, j%4 = 2 → ¬Leading P Q G j 0 0)
    (h₁ : ∀ j v, Leading P Q G j 1 v → v = 0) :
    Leading P Q G 2 2 0 := by
  obtain ⟨A,ha,hb⟩ := s.singular hg (h := 6) (by decide) (i := 96) (by decide) (by decide)
    (by norm_num [Fin.sum_univ_succ,order]) (by unfold total; intros; omega) he
  let π : Fin 7 → Fin 7 := ![2,1,0,3,6,5,4]
  have hu : ∀ i j, i < j → A i (π j) = 0 := by
    have h : ∀ i j : Fin 7, i < j → total i (π j) = 1 ∨
        (rem i (π j)+2*total i (π j))%4 ≠ 2 := by decide +kernel
    intro i j hij
    have ht := hb i (π j)
    rcases h i j hij with h|h
    · rw [h] at ht
      exact h₁ _ _ ht
    exact hk (by unfold total; omega) ht h
  obtain ⟨i,hi⟩ := pivot ha π (by decide +kernel) hu
  have ht := hb i (π i)
  rw [hi] at ht
  have h : ∀ i : Fin 7, total i (π i) = 0 ∧ rem i (π i)%4 = 2 ∨
      total i (π i) = 2 ∧ rem i (π i) = 2 := by decide +kernel
  rcases h i with ⟨h,hj⟩|⟨h,hj⟩
  · rw [h] at ht
    exact (h₀ _ hj ht).elim
  rwa [h,hj] at ht

theorem Input.twelve (s : Input P Q B f J M) (hg : Rank G 4)
    (he : Early P Q G 4) (hk : Skew P Q G)
    (h₀ : ∀ j, j%4 = 2 → ¬Leading P Q G j 0 0)
    (h₁ : ∀ j v, Leading P Q G j 1 v → v = 0)
    (h₂ : ∀ j v, Leading P Q G j 2 v → v = 0) :
    ∃ j, j%4 = 0 ∧ Leading P Q G j 3 0 := by
  obtain ⟨A,ha,hb⟩ := s.singular hg (h := 11) (by decide) (i := 192) (by decide) (by decide)
    (by norm_num [Fin.sum_univ_succ,order]) (by unfold total; intros; omega) he
  let π : Fin 12 → Fin 12 := ![2,1,0,3,8,11,10,9,4,7,6,5]
  have hu : ∀ i j, i < j → A i (π j) = 0 := by
    have h : ∀ i j : Fin 12, i < j → total i (π j) = 1 ∨ total i (π j) = 2 ∨
        (rem i (π j)+2*total i (π j))%4 ≠ 2 := by decide +kernel
    intro i j hij
    have ht := hb i (π j)
    rcases h i j hij with h|h|h
    · rw [h] at ht
      exact h₁ _ _ ht
    · rw [h] at ht
      exact h₂ _ _ ht
    exact hk (by unfold total; omega) ht h
  obtain ⟨i,hi⟩ := pivot ha π (by decide +kernel) hu
  have ht := hb i (π i)
  rw [hi] at ht
  have h : ∀ i : Fin 12, total i (π i) = 0 ∧ rem i (π i)%4 = 2 ∨
      total i (π i) = 3 ∧ rem i (π i)%4 = 0 := by decide +kernel
  rcases h i with ⟨h,hj⟩|⟨h,hj⟩
  · rw [h] at ht
    exact (h₀ _ hj ht).elim
  rw [h] at ht
  exact ⟨_,hj,ht⟩

end J2.ThreeNinetyEight.ExtraEleven
