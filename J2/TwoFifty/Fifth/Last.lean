module

public import J2.TwoFifty.Fifth.Sheet

/-! # Projection to the sixth layer after eliminating the first three -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold

variable {K : Type*} [Field K] {s : Stage} {T : Board K} {r k m : ℕ}

def project (T : Board K) : Board K := fun r k m =>
  if Used .last r ∧ (m = 0 ∨ m = 6) then T r k m else 0

theorem shared (hr : Used .last r) : Used s r := by
  simp only [Used,Root] at hr ⊢
  rcases hr with h|h|h|⟨_,h⟩|⟨_,h⟩ <;> first | contradiction | simp [h]

theorem project_zero {t : ℕ} {w : Kernel K} (hr : Used .last r) (ht : Used .last t)
    (hm : m ≤ 6) (hv : ∀ r k j, 0 < j → j ≤ 3 → T r k j = 0)
    (hz : Fold.row (T r) (T t) w k m = 0) : Fold.row (project T r) (project T t) w k m = 0 := by
  by_cases h : m = 0 ∨ m = 6
  · rw [← hz]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b hb
    have := Finset.mem_range.mp hb
    by_cases hb' : b = 0 ∨ b = 6
    · simp only [project,ite_eq_left (And.intro hr hb'),
        ite_eq_left (And.intro ht (show m-b = 0 ∨ m-b = 6 by omega))]
    rcases (show b ≤ 3 ∨ m-b ≤ 3 by omega) with he|he
    · simp [project,hb',hv r a b (by omega) he]
    · simp [project,hb',hv t (k-a) (m-b) (by omega) he]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b hb
  have := Finset.mem_range.mp hb
  by_cases hh : b = 0 ∨ b = 6
  · simp [project,show ¬(m-b = 0 ∨ m-b = 6) by omega]
  simp [project,hh]

theorem Sheet.last (h : Sheet s 6 T) (h₆ : T 4 1 6 ≠ 0)
    (hv : ∀ r k j, 0 < j → j ≤ 3 → T r k j = 0) : Actual .last (project T) := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,4,1,6,by decide,by decide,?_⟩
  · intro r k m hm hn
    unfold project at hn
    split at hn
    · rename_i hh
      obtain ⟨_,hk,h₁,h₂,h₃,_,h₄,h₅,h₆,h₇,_⟩ := cell_spec.mp (h.sparse _ _ _ hm hn)
      exact cell_spec.mpr ⟨hh.1,hk,h₁,h₂,h₃,by simp,h₄,h₅,h₆,h₇,by simp,fun _ => hh.2⟩
    exact (hn rfl).elim
  · intro k m hm ht
    exact project_zero (by decide) (by decide) hm hv (h.jac k m hm ht)
  · intro r hr k m hm ht
    have he : r = 2 := by simpa [Root] using hr
    subst r
    exact project_zero (by decide) (by decide) hm hv (h.moment _ (.inl rfl) k m hm ht)
  · intro r hr
    simp [project,hr,h.base r (shared hr)]
  · simpa [project,Used] using h.lead
  · simpa [project,Used] using h₆

theorem Sheet.test (h : Sheet s 6 T) (h₆ : T 4 1 6 ≠ 0) :
    Actual s T ∨ Actual .last (project T) := by
  have hl : 3 ≤ s.limit ∧ s.limit ≤ 6 := by cases s <;> decide
  by_cases hh : ∃ r k m, 0 < m ∧ m ≤ s.limit ∧ T r k m ≠ 0
  · exact Or.inl ⟨⟨⟨fun r k m hm => h.sparse _ _ _ (hm.trans hl.2),
      fun k m hm => h.jac _ _ (hm.trans hl.2),
      fun r hr k m hm => h.moment _ hr _ _ (hm.trans hl.2)⟩,h.base,h.lead⟩,hh⟩
  exact Or.inr (h.last h₆ fun r k m hm hm' => by
    by_contra hn
    exact hh ⟨r,k,m,hm,hm'.trans hl.1,hn⟩)

end J2.TwoFifty.Fifth
