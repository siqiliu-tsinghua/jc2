module

public import J2.UnitGap.Reduction
public import J2.UnitGap.Probe
public import J2.UnitGap.Input
public import J2.TwoFiftyFive.Triple.Column

/-! # The ten-degree inner column cannot occur -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple Poles

open scoped Classical

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable [CharZero K] [IsAlgClosed K]

theorem no_triples (hf : f.Monic) (hd : f.natDegree = 10)
    (hz : f.rootMultiplicity 0 = 1) (ht : ∀ t, f.rootMultiplicity t ≤ 3)
    (hc : ∃ S, Clock 4 5 f S 1) (hw : PowerMoments f 3 7 1)
    (hn : (group f 3).Nonempty) : False := by
  have h₀ := hw.count (by decide) hn
  obtain ⟨S,hS⟩ := hc
  have hh : 1 < S.natDegree := by
    have he : group f 3 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact h₀.trans_le ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _)))
  obtain ⟨s,u,hu,he,hs,hm,hf',hv⟩ := clock_input hS hf (by rw [hd]; decide) hh
  let m := fun i => f.rootMultiplicity i
  have h₁ : fibre s m 3 = group f 3 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 3)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem hf.ne_zero).mpr (by omega)),hi⟩⟩
  rw [hd] at he hm
  have h₂ : Ten s m := by
    refine ⟨by omega,hm,fun i _ => ht i,?_,by rw [num,h₁]; exact h₀⟩
    exact Finset.card_pos.mpr ⟨0,mem_fibre.mpr
      ⟨hs ((GD.root_mem hf.ne_zero).mpr (by rw [hz]; decide)),hz⟩⟩
  have h₃ : (group f 3).card ≤ 1+2 := by
    have := (counts h₂.upper).2
    rw [h₂.total] at this
    rw [← h₁]
    change num s m 3 ≤ _
    omega
  obtain ⟨a,b,c,hp,hl⟩ := affine_powers hw (by omega) h₁ h₃ hf'
  exact h₂.impossible (by norm_num [sign,m] at hv ⊢; exact hv) hu hp hl

theorem impossible (g : Route P Q H z k) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨U,V,t,J,h,hp,hq⟩ := input g hk
  obtain ⟨hz,ht,hk'⟩ := small g hk
  let F := GD.unitLeading (col H)
  have hf := h.inner
  by_cases hn : (group F 3).Nonempty
  · have hw : PowerMoments F 3 7 1 := by
      refine hf.five_three_of_tests (by decide) ht ?_
      intro j hj
      rw [show j = 0 by omega]
      exact h.single hp hq
    exact no_triples hf.monic hf.degree hz ht hf.clock hw hn
  have h₂ (x : K) : F.rootMultiplicity x ≤ 2 := by
    have hug : F.rootMultiplicity x ≤ 3 := ht x
    by_contra! hh
    exact hn ⟨x,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
  have hw := hf.five_two_of_tests (by decide) h₂ (l := 3) (fun _ => h.three hp hq)
  obtain ⟨S,hS⟩ := hf.clock
  refine hw.no_doubles hf.monic hS (by decide) (by rw [hf.degree]; decide) hz h₂
    ⟨z^5,(mem_group (by decide : 0 < 2)).mpr ?_⟩
  exact le_antisymm (h₂ _) (by rw [hk']; omega)

theorem fifth (g : Routed P Q H z 2 3 75 15 45 10 5 1 5 4 2
    ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩) : False :=
  impossible g (.inl rfl)

theorem sixth (g : Routed P Q H z 2 3 75 15 45 10 5 1 5 4 3
    ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩) : False :=
  impossible g (.inr rfl)

end J2.UnitGap
