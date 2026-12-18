module

public import J2.Eight360.Pair
public import J2.Eight360.Seventeen
public import J2.Eight351.Column

/-! # The two opposite signals would force a balanced clock -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Octuple Eightfold ClockReduction Eight351.Reduction
open TwoFiftyFive.Triple (num)
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}

theorem Doublet.group (g : Doublet f z w) : Poles.group f 8 = {z,w} := by
  ext i
  rw [mem_group (by decide : 0 < 8),Finset.mem_insert,Finset.mem_singleton]
  by_cases hi : i ∈ [z,w]
  · simpa [g.high i hi] using hi
  simp at hi
  have := g.low i hi.1 hi.2
  simp [hi,show f.rootMultiplicity i ≠ 8 by omega]

variable [CharZero K] [IsAlgClosed K]

theorem Relay.common (t : Relay P Q f J α β) (g : Doublet f z w) :
    ∃ q ≠ 0, ∀ i ∈ group f 8, ∃ v, Angle.Law (3*J) (amplitude f 8 i) v ∧
      ClockReduction.gap (group f 8) id i * v = q := by
  have law (i : K) (hi : i ∈ [z,w]) :
      ∃ v, v ≠ 0 ∧ Signal (fromP α P) (fromQ β Q) i v ∧ Angle.Law (3*J) (amplitude f 8 i) v := by
    obtain ⟨F,hF,hn⟩ := order_factor t.inner.monic.ne_zero i
    rw [g.high i hi] at hF
    rw [amplitude_factor hF]
    exact signal_law t.inner (g.high i hi) hF hn
  obtain ⟨a,ha,sa,ea⟩ := law z (by simp)
  obtain ⟨b,_,sb,eb⟩ := law w (by simp)
  have h := t.cancel g sa sb
  rw [g.group]
  refine ⟨(z-w)*a,mul_ne_zero (sub_ne_zero.mpr g.ne) ha,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi <;> subst i
  · exact ⟨a,ea,by simp [ClockReduction.gap,g.ne]⟩
  refine ⟨b,eb,?_⟩
  rw [ClockReduction.gap,Finset.erase_insert_of_ne g.ne]
  simp
  linear_combination -(z-w)*h

theorem Relay.pair (t : Relay P Q f J α β) (g : Doublet f z w) : False := by
  obtain ⟨q,hq,hq'⟩ := t.common g
  have hh : (group f 8).card = 2 := Finset.card_eq_two.mpr ⟨z,w,g.ne,g.group⟩
  obtain ⟨S,hS⟩ := t.inner.clock
  have hsd : 1 < S.natDegree := by
    have he : group f 8 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 2) (hh.ge.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,r,hr,he,hs,ht,hf,hv⟩ := clock_input hS t.inner.monic
    (by rw [t.inner.degree]; decide) hsd
  let m := fun i => f.rootMultiplicity i
  have hm : fibre s m 8 = group f 8 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 8)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem t.inner.monic.ne_zero).mpr (by omega)),hi⟩⟩
  rw [t.inner.degree] at he ht
  have h₁ : Each s m := by
    intro i _
    unfold m
    by_cases hi : i ∈ [z,w]
    · exact .inr (.inr (g.high i hi))
    simp at hi
    have := g.low i hi.1 hi.2
    omega
  have h₂ : num s m 8 = 2 := by rw [num,hm]; exact hh
  exact clock_false h₁ h₂ (by omega) ht hr (by norm_num [sign,m] at hv ⊢; exact hv)
    (balanced_of_common hf hm hq hq')

end J2.Eight360
