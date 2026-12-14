module

public import J2.TwoFifty.Fifth.Moment

/-! # From the octuple branch to an inhabited finite system -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {γ : ℤ} {k m : ℕ}

theorem source_top (h : Frame P Q z J) : read 16 P 3 0 ≠ 0 := by
  intro hn
  have ht : At (4*4+4*10) 11 0 66 1 := by constructor <;> decide
  have he := ht.jac (r := 4) (s := 10) h.low h.high
  have hu : Fold.row (read 16 P) (read 40 Q) (coeffs (jacWeight 4 10)) 11 0 = 0 := by
    simp only [Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hh
    have h₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
    have h₂ := right_ne_zero_of_mul hh
    have h₃ := of_read h₁
    have h₄ := of_read h₂
    unfold At at h₃ h₄
    exact h₁ (by rwa [show i = 3 by omega])
  change Fold.row (read 16 P) (read 40 Q) _ 11 0 = entry (y K*localJac 20 50 P Q) 66 1 at he
  rw [hu,h.source,show y K*(C J*x K^66) = C J*(x K^66*y K^1) by ring,entry_monomial,
    ite_eq_left (by decide)] at he
  exact h.jn he.symm

theorem sixth [CharZero K] (h : Frame P Q z J) : read 16 P 1 6 ≠ 0 := by
  rw [(show At 16 1 6 0 17 by constructor <;> decide).read_eq,
    entry,← border_coeff,h.p,Polynomial.coeff_X_pow_mul',ite_eq_left (by decide),
    Polynomial.coeff_X_add_C_pow]
  norm_num [Nat.choose,h.zn]

variable [CharZero K] [IsAlgClosed K]

theorem Ready.first (h : Ready P Q z J γ) (hm : m ≤ 6)
    (ht : part z 16 4 P k m ≠ 0) : cell (stage γ) 4 k m = true := by
  have hv := part_ne ht
  have hw := of_read hv
  unfold At at hw
  have hh : stage γ ≠ .last := by unfold stage; split <;> simp
  have h₁ : stage γ = .plain → k ≤ 4 := by
    intro hγ
    simp [stage] at hγ
    subst γ
    exact le_of_not_gt fun hi => hv (off (v := 4) (h.toPair.left₁ h.edge.right) hi)
  have h₂ : ¬(k = 4 ∧ m = 4) := by
    rintro ⟨rfl,rfl⟩
    exact hv (((show At 16 4 4 20 0 by constructor <;> decide).read_eq _).trans h.fourth)
  rw [cell_spec]
  norm_num [Used,power,height,hh]
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Ready.second (h : Ready P Q z J γ) (hm : m ≤ 6)
    (ht : part z 40 10 Q k m ≠ 0) : cell (stage γ) 10 k m = true := by
  have hv := part_ne ht
  have hw := of_read hv
  unfold At at hw
  have hh : stage γ ≠ .last := by unfold stage; split <;> simp
  have h₁ : ¬(k = 2 ∧ m = 2) := by
    rintro ⟨rfl,rfl⟩
    exact hv (((show At 40 2 2 10 32 by constructor <;> decide).read_eq _).trans h.square)
  have h₂ : ¬(k = 6 ∧ m = 6) := by
    rintro ⟨rfl,rfl⟩
    exact hv (((show At 40 6 6 30 16 by constructor <;> decide).read_eq _).trans h.linear)
  rw [cell_spec]
  norm_num [Used,power,height,hh]
  omega

theorem Ready.actual (h : Ready P Q z J γ) : ∃ s, ∃ T : Board K, Actual s T := by
  choose F hF hm using h.moments
  let T : Board K := fun r => if r = 4 then part z 16 4 P else
    if r = 10 then part z 40 10 Q else F r
  have ht : T 4 1 6 ≠ 0 := by simpa [T,part,scale,h.zn] using sixth h.toFrame
  have hs : Sheet (stage γ) 6 T := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro r k m hl
      unfold T
      split
      · subst r; exact h.first hl
      split
      · subst r; exact h.second hl
      exact hF r k m hl
    · intro k m _ hu
      change Fold.row (part z 16 4 P) (part z 40 10 Q) _ k m = 0
      unfold part
      rw [scaled,jac_zero (k := k) (m := m) (r := 4) (s := 10) (N := 66)
        h.low h.high h.source (by unfold At; omega),zero_mul]
    · intro r hr k m _ hk
      have h₁ : r ≠ 4 := by unfold Root at hr; omega
      have h₂ : r ≠ 10 := by unfold Root at hr; omega
      simpa [T,h₁,h₂] using (hm r hr).2 k m hk
    · intro r hr
      rcases hr with rfl|rfl|hr
      · exact part_base h.zn h.p
      · exact part_base h.zn h.q
      have h₁ : r ≠ 4 := by unfold Root at hr; omega
      have h₂ : r ≠ 10 := by unfold Root at hr; omega
      simpa [T,h₁,h₂] using (hm r hr).1
    · simpa [T,part,scale,h.zn] using source_top h.toFrame
  rcases hs.test ht with ha|ha <;> exact ⟨_,_,ha⟩

theorem actual (h : Branch P Q R z 50 2 5 40 10 5 1 10 4 8) :
    ∃ s, ∃ T : Board K, Actual s T := by
  obtain ⟨U,V,t,J,H,hv⟩ := input h
  obtain ⟨A,B,g,hl⟩ := H.descend (by decide : 2 ≤ 6) hv
  rcases g.cases hl with ⟨L,M,f,hm⟩|hh
  · obtain ⟨_,_,w⟩ := f.normalize ⟨hm,Or.inl rfl⟩
    exact w.actual
  obtain ⟨_,_,w⟩ := g.normalize ⟨hl,Or.inr ⟨rfl,hh⟩⟩
  exact w.actual

end J2.TwoFifty.Fifth
