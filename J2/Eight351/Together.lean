module

public import J2.Eight351.Column
public import J2.Eight351.Obstruction

/-! # The two leading moments cannot both vanish on the direct face -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

open Octuple Eightfold Minors Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}

variable {u w a b c : K}

open ClockReduction Reduction
open TwoFiftyFive.Triple (num)

theorem voices (h : Face 2 3 3 2 30 P Q f J) (g : Trio f z w u) :
    ∃ a b c, Signal P Q z a ∧ Signal P Q w b ∧ Signal P Q u c ∧
      (a+b+c ≠ 0 ∨ z*a+w*b+u*c ≠ 0) := by
  have law (i : K) (hi : i ∈ [z,w,u]) :
      ∃ v, v ≠ 0 ∧ Signal P Q i v ∧ Angle.Law (3*J) (amplitude f 8 i) v := by
    obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero i
    rw [g.high i hi] at hF
    rw [amplitude_factor hF]
    exact signal_law h (g.high i hi) hF hn
  obtain ⟨a,ha,sa,ea⟩ := law z (by simp)
  obtain ⟨b,_,sb,eb⟩ := law w (by simp)
  obtain ⟨c,_,sc,ec⟩ := law u (by simp)
  refine ⟨a,b,c,sa,sb,sc,?_⟩
  by_contra! h₀
  obtain ⟨q,hq,hq'⟩ := Reduction.common g ha h₀.1 h₀.2 ea eb ec
  have hh : (group f 8).card = 3 := by
    have hn := g.distinct
    simp at hn
    rw [trio_fibre g]
    exact Finset.card_eq_three.mpr ⟨z,w,u,hn.2.1.1,hn.2.1.2,hn.2.2,rfl⟩
  obtain ⟨S,hS⟩ := h.clock
  have hsd : 1 < S.natDegree := by
    have he : group f 8 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 3) (hh.ge.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,r,hr,he,hs,ht,hf,hv⟩ := clock_input hS h.monic (by rw [h.degree]; decide) hsd
  let m := fun i => f.rootMultiplicity i
  have hm : fibre s m 8 = group f 8 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 8)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by omega)),hi⟩⟩
  have hd : Reduction.Rows s m := by
    rw [h.degree] at he ht
    have h₁ : Each s m := by
      intro i _
      unfold m
      by_cases hi : i ∈ [z,w,u]
      · exact .inr (.inr (g.high i hi))
      have := g.low i hi
      omega
    have h₂ : num s m 8 = 3 := by rw [num,hm]; exact hh
    have h₃ := h₁.count
    have h₄ := h₁.total
    change ∑ i ∈ s, m i = 30 at ht
    exact ⟨h₁,h₂,by omega,by omega⟩
  exact Reduction.impossible hd hr (by norm_num [Reduction.sign,m] at hv ⊢; exact hv)
    (balanced_of_common hf hm hq hq')

end J2.Eight351
