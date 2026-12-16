module

public import J2.LightRows.Sides
public import J2.ThreeNineteen.Table
public import J2.TwoSeventy.Fifteen

/-! # Four light points and the two multiplicity classes in height fifteen -/

@[expose] public section
noncomputable section
namespace J2.LightRows
open Polynomial Residue Poles Opposite PairColumns

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ}

theorem fifteen (g : Routed P Q H z 2 3 90 15 70 15 5 1 5 4 k ⟨70,5,[]⟩)
    (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨L,κ,hp,hz,hc⟩ := g.forward
  have hm : ∀ q ∈ (Sieve.Edge.mk 70 15 5 1 5 4 k).corners 2 3,
      q.2.sum = 14 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 14 := (masses_total L).symm.trans hs
  have ho := g.toBranch.column_positions hp
  rw [hd] at ho
  let F := GD.unitLeading (col H)
  have h₀ : F.rootMultiplicity 0 = 1 := ho.order_zero
  have hl (t : K) : F.rootMultiplicity t ≤ 3 := by
    by_cases ha : t = 0
    · rw [ha,h₀]; decide
    unfold F
    rw [ho.order ha,pow_one]
    by_cases hn : L.rootMultiplicity t = 0
    · omega
    exact ht _ ((masses_mem L).mpr ⟨t,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hs := light hT g.centered (by decide) (lo := 315) (hi := 319)
    (by decide) (by decide) (d := 5) (by rw [Sieve.to319]; decide +kernel)
  obtain ⟨U,V,J,hf,ht'⟩ := series g.toBranch (hT.minimal.horizontal hT.left)
    (by decide) (e := 10) rfl
  have hw : PowerMoments F 3 7 2 := by
    apply TwoFiftyFive.fifteen_three_of_tests hf hl
    exact tests (m := 70) hT (hT.order_zero g.centered) hs ht' (by decide) (by decide)
      (k := 6) (by decide) (by decide) (by decide)
      (fun _ _ {_ _} hp => hf.five_delay (by decide) (.inl ⟨rfl,hl⟩) hp)
      (by intro j hj; omega)
  by_cases h₄ : (group F 3).Nonempty
  · exact (TwoFiftyFive.TripleColumn.mk hf.monic hf.degree h₀ hl hf.clock hw
      (hw.count (by decide) h₄)).impossible
  have h₅ (w : K) : F.rootMultiplicity w ≤ 2 := by
    have := hl w
    by_contra! hn
    exact h₄ ⟨w,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
  obtain ⟨S,hS⟩ := hf.clock
  have hu : PowerMoments F 2 3 4 := by
    apply TwoFiftyFive.fifteen_two_of_tests hf h₅
    exact tests (m := 70) hT (hT.order_zero g.centered) hs ht' (by decide) (by decide)
      (k := 6) (by decide) (by decide) (by decide)
      (fun _ _ {_ _} hp => hf.five_delay (by decide) (.inr ⟨rfl,h₅⟩) hp)
      (by intro j hj; omega)
  refine hu.no_four hf.monic hf.degree hS h₀ h₅ ⟨z^5,?_⟩
  apply (mem_group (by decide : 0 < 2)).mpr
  have := h₅ (z^5)
  unfold F at *
  rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz] at this ⊢
  omega

theorem thirtyFirst (g : Routed P Q H z 2 3 90 15 70 15 5 1 5 4 2 ⟨70,5,[]⟩) : False := by
  exact fifteen g (.inl rfl)

theorem thirtySecond (g : Routed P Q H z 2 3 90 15 70 15 5 1 5 4 3 ⟨70,5,[]⟩) : False := by
  exact fifteen g (.inr rfl)

end J2.LightRows
