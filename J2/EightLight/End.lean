module

public import J2.EightLight.Factor
public import J2.EightLight.Noncancel
public import J2.Eightfold.Paired
public import J2.Eightfold.Full

/-! # Excluding a height-24 column with two eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Polynomial Poles Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K} {γ g : ℕ}

theorem box (h : Face 2 3 3 2 24 P Q f J)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : f.rootMultiplicity z = 8)
    (hp : Bound (axis 0) P 6) (hq : Bound (axis 0) Q 9) : False := by
  have hm : Many 24 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨h.translate z,?_,?_⟩
    · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,ht]
    intro a
    rw [order_comp h.monic.ne_zero (by simp)]
    exact ho _
  have h₀ : (f.comp (X+C z)).rootMultiplicity (-z) = 1 := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,neg_add_cancel,hz]
  obtain ⟨b,M,_,s,hd⟩ := hm.paired (by decide) le_rfl ⟨-z,h₀⟩
    (center_bound hp z) (center_bound hq z)
  obtain ⟨S,hc⟩ := hm.clock
  obtain ⟨L,G,d,dl,hl,hg⟩ := Mother.from_square hc s (k := 4) (n := 6)
    (by omega) le_rfl rfl (by intro t; rcases hm.orders t with h|h <;> omega)
  exact no_factor dl hl hg

theorem impossible (h : Data 2 3 3 2 24 γ P Q R f J) (hγ : 0 < γ)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : f.rootMultiplicity z = 8) : False := by
  have hr := third h.toFace (h.table.forward 30) rfl hz ho ht
  obtain ⟨U,V,W,g,hu,hv⟩ := h.bounds_of_residue (z := z) hγ (by decide)
    (by decide) (p := 7) (by decide) rfl (by omega) (by omega) hr
  exact box g.toFace hz ho ht hu hv

theorem positions (h : Branch P Q H z g 2 3 69 24 3 1 3 2 8) :
    let f := GD.unitLeading (col H)
    f.rootMultiplicity 0 = 1 ∧
    (∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 8) ∧
    f.rootMultiplicity (z^3) = 8 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 3 h.root_ne)
  rw [pow_one,hz] at ht
  have h₀ := Cover.positive_zero h
  refine ⟨by omega,?_,ht⟩
  intro t
  by_cases he : t = 0
  · subst t; omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 69 24 3 1 3 2 8).corners 2 3 =
    [(0,[8,8,1,1,1,1,1,1,1])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  simp [hc.2] at hm
  omega

theorem first (h : Branch P Q H z 93 2 3 69 24 3 1 3 2 8) : False := by
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨h₀,ho,ht⟩ := positions h
  exact impossible d (by decide) h₀ ho ht

end J2.EightLight
