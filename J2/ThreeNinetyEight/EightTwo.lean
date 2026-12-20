module

public import J2.ThreeNinetyEight.EightExtra
public import J2.Poles.Nodes

/-! # Multiplicity counts and the two-site budget for the extra triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

open scoped Classical

theorem cases (h : Branch P Q H z 132 2 3 96 33 3 1 3 2 8) :
    let f := GD.unitLeading (col H)
    f.rootMultiplicity 0 = 1 ∧ (∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8) ∧
      ((group f 8).card = 2 ∨ (group f 8).card = 3 ∨ (group f 8).card = 4) := by
  dsimp only
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 96 33 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1,1,1,1,1,1,1]),(0,[8,8,8,8])] by decide +kernel,
    List.mem_cons,List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  have h₀ := h.column_positions ho
  let F := GD.unitLeading (col H)
  have hn : F.rootMultiplicity 0 = 1 := by unfold F; omega
  have hd (t : K) (ht : t ≠ 0) : F.rootMultiplicity t = L.rootMultiplicity t := by
    simpa using h₀.order ht
  refine ⟨hn,?_,?_⟩
  · intro t
    by_cases ht : t = 0
    · rw [ht,hn]; exact .inl le_rfl
    rw [hd _ ht]
    by_cases h' : L.rootMultiplicity t ≤ 1
    · exact .inl h'
    have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem h₀.ne).mpr (by omega),rfl⟩
    rcases hc with hc|hc|hc <;> simp [hc.2] at hm <;> omega
  have he : group F 8 = group L 8 := by
    ext t
    rw [mem_group (by decide : 0 < 8),mem_group (by decide : 0 < 8)]
    by_cases ht : t = 0
    · rw [ht,hn,rootMultiplicity_eq_zero (show ¬ L.IsRoot 0 from h₀.nz)]
      decide
    rw [hd _ ht]
  rw [he,group,← show ((Opposite.masses L).map fun n => if n = 8 then 1 else 0).sum =
      (L.roots.toFinset.filter fun t => L.rootMultiplicity t = 8).card by
        rw [Opposite.masses_sum,Finset.card_filter]]
  rcases hc with hc|hc|hc <;> rw [hc.2] <;> decide

theorem Input.pair (t : Input P Q f J) (hne : z ≠ w)
    (hz : f.rootMultiplicity z = 8) (hw : f.rootMultiplicity w = 8)
    (hr : ∀ x, x ≠ z → x ≠ w → f.rootMultiplicity x ≤ 1) : False := by
  have p : Pair (left P) (right Q) 66 z w := by
    refine ⟨by decide,hne,?_,?_,?_,t.face.source⟩
    · rw [t.face.first,order_pow t.face.monic.ne_zero,hz]
    · rw [t.face.first,order_pow t.face.monic.ne_zero,hw]
    intro x h₁ h₂
    rw [t.face.first,order_pow t.face.monic.ne_zero]
    have := hr x h₁ h₂
    omega
  obtain ⟨μ,h₁⟩ := local_block t.face hz hne
  obtain ⟨ν,h₂⟩ := local_block t.face hw hne.symm
  obtain ⟨A,M,ha,ht⟩ := RationalMinors.rows (Q := Q) t.first (by decide) t.top 7
  have hd := mul_ne_zero ha t.top
  obtain ⟨hn,ho⟩ := ht.origin t.first (by decide) t.upper t.upper' t.unit hd
    (h := 8) (n := 30) (l := 32) (by decide) (fun g e => p.full h₁ h₂ g e)
  have hv := ht.budget t.keller t.first (by decide) hd (by decide) hn
    (k := 3) t.degree (by decide) t.infinity (by decide)
    (fun x hx => (t.light hx).trans_lt (by decide)) (n := 184) (by omega)
  rw [t.heavy] at hv
  exact (by decide : ¬ (8*8*192 ≤ 184*66)) hv

theorem Input.two (t : Input P Q f J)
    (hs : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hc : (group f 8).card = 2) : False := by
  obtain ⟨z,w,hne,he⟩ := Finset.card_eq_two.mp hc
  have h₈ (a : K) : f.rootMultiplicity a = 8 ↔ a = z ∨ a = w := by
    rw [← mem_group (by decide : 0 < 8),he,Finset.mem_insert,Finset.mem_singleton]
  have hz := (h₈ z).mpr (.inl rfl)
  have hw := (h₈ w).mpr (.inr rfl)
  apply t.pair hne hz hw
  intro x h₁ h₂
  exact (hs x).resolve_right (fun ht => ((h₈ x).mp ht).elim h₁ h₂)

end J2.ThreeNinetyEight.Extra
