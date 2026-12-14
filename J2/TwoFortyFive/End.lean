module

public import J2.TwoFortyFive.Three
public import J2.TwoFortyFive.Pair
public import J2.Path.Crossing

/-! # All three double-root profiles at degree 245 -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f : Polynomial K} {J z a : K}

theorem exclude (h : Input P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (ha : f.rootMultiplicity a = 2) (ho : ∀ z, f.rootMultiplicity z ≤ 2) : False := by
  by_cases hl : ∀ z, z ≠ a → f.rootMultiplicity z ≤ 1
  · exact single h hz ha hl
  push Not at hl
  obtain ⟨b,hb,hb'⟩ := hl
  have hb₂ : f.rootMultiplicity b = 2 := by have := ho b; omega
  by_cases ht : ∀ z, z ∉ [a,b] → f.rootMultiplicity z ≤ 1
  · exact two h hz ha hb₂ hb.symm ht
  push Not at ht
  obtain ⟨c,hc,hc'⟩ := ht
  simp at hc
  exact three h hz ha hb₂ (show f.rootMultiplicity c = 2 by have := ho c; omega)
    hb.symm (Ne.symm hc.1) (Ne.symm hc.2) ho

theorem main (h : Branch P Q H z 49 3 5 42 7 7 1 7 6 2) : False := by
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 42 7 7 1 7 6 2).corners 3 5 =
    [(0,[2,1,1,1,1]),(0,[2,2,1,1]),(0,[2,2,2])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 7 h.root_ne)
  rw [pow_one,hz] at ht
  have h₀ := Cover.positive_zero h
  apply exclude g (by omega) ht
  intro t
  by_cases he : t = 0
  · subst t; omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 2
  · exact hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  rcases hc with hc|hc|hc <;> simp [hc.2] at hm <;> omega

end J2.TwoFortyFive
