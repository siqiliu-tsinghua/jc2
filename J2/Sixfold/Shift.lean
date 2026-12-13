module

public import J2.Sixfold.Split

/-! # Translations strictly before a given slope -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue OneForty

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c k r s : ℕ}

theorem same (h : Shifts r s c k P Q U V) (t : Tie U V r s k a b) (he : a ≤ b) :
    U = P ∧ V = Q := by
  cases h with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t₀ _ H hz =>
    have := H.after t₀ hz t
    have := Nat.le_mul_of_pos_right b t₀.ap
    omega

theorem linear (h : Shifts r s c k P Q U V) (t : Tie U V r s k a b) (he : a ≤ 2*b) :
    ∃ z : K, U = subst (x K) (shiftY 1 z) P ∧ V = subst (x K) (shiftY 1 z) Q := by
  cases h with
  | refl => exact ⟨0,by simp [shiftY],by simp [shiftY]⟩
  | @push A B F n z path t₀ _ H hz =>
    have hl := H.after t₀ hz t
    have hn : n = 1 := by
      have := t₀.ap
      rw [mul_comm] at hl
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right
        (lt_of_lt_of_le hl he))) this
    subst n
    obtain ⟨rfl,rfl⟩ := same path t₀ le_rfl
    exact ⟨z,rfl,rfl⟩

theorem quadratic (h : Shifts r s c k P Q U V) (t : Tie U V r s k a b) (he : a ≤ 3*b) :
    ∃ z w : K, U = near 0 z w P ∧ V = near 0 z w Q := by
  cases h with
  | refl => exact ⟨0,0,by simp [near],by simp [near]⟩
  | @push A B F n z path t₀ _ H hz =>
    have hl := H.after t₀ hz t
    rw [mul_comm] at hl
    have hn : n ≤ 2 := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hl he))
    have := t₀.ap
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := same path t₀ le_rfl
      exact ⟨z,0,by simp [near,shiftY],by simp [near,shiftY]⟩
    obtain ⟨w,rfl,rfl⟩ := linear path t₀ le_rfl
    refine ⟨w,z,?_,?_⟩
    all_goals
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
      congr 2
      ring

variable [CharZero K] [IsAlgClosed K]

theorem five (h : Chart P Q 2 3 8 4 5) :
    ∃ z : K, Chart (subst (x K) (shiftY 1 z) P) (subst (x K) (shiftY 1 z) Q) 2 3 8 4 5 ∧
      Tie (subst (x K) (shiftY 1 z) P) (subst (x K) (shiftY 1 z) Q) 2 3 5 3 2 := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 3 2) (by decide)
  obtain ⟨z,rfl,rfl⟩ := linear path t (by decide)
  exact ⟨z,h',t⟩

theorem three (h : Chart P Q 2 3 2 3 3) : Tie P Q 2 3 3 1 2 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨rfl,rfl⟩ := same path t (by decide)
  exact t

theorem single (h : Chart P Q 2 3 4 14 1) {w : ℤ} (hp : Grid P 11 5 w) :
    Tie P Q 2 3 1 3 2 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 3 2) (by decide)
  cases path with
  | refl => exact t
  | @push A B F n z path t₀ _ H hz =>
    have hl := H.after t₀ hz t
    have := t₀.ap
    have hn : n = 1 := by omega
    subst n
    obtain ⟨rfl,rfl⟩ := same path t₀ le_rfl
    exact absurd (hp.pure H hz h.rp h.kp h.first.mem) (by decide)

end J2.Sixfold
