module

public import J2.Eightfold.Five.Factor
public import J2.Eightfold.Five.Exclude
public import J2.Eightfold.Full
public import J2.Eightfold.Cancellation

/-! # The height-21 column with one or two octuples -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyThree
open Polynomial Residue Poles Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K} {γ : ℕ}

theorem impossible21 (h : Data 2 3 3 2 21 γ P Q R f J) (hγ : 0 < γ)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : f.rootMultiplicity z = 8) : False := by
  have hr : entry R 3 (2*21-1) ≠ 0 := by
    intro he
    obtain ⟨M,G,hg,hc⟩ := chart_of_cancel h.toFace (h.table.forward 30) rfl (m := 5)
      (n := 7) rfl (by decide) rfl hz ho ht he
    exact Mother.Five.exclude hg hc
  obtain ⟨U,V,W,g,hu,hv⟩ := h.bounds_of_residue (z := z) hγ (by decide)
    (by decide) (p := 6) (by decide) rfl (by omega) (by omega) hr
  have hm : Many 21 (center z U) (center z V) (f.comp (X+C z)) J := by
    refine ⟨g.toFace.translate z,?_,?_⟩
    · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,ht]
    intro a
    rw [order_comp h.monic.ne_zero (by simp)]
    exact ho _
  have hs : (f.comp (X+C z)).rootMultiplicity (-z) = 1 := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,neg_add_cancel,hz]
  obtain ⟨a,M,_,s,hd⟩ := hm.paired (by decide) (by decide) ⟨-z,hs⟩
    (center_bound hu z) (center_bound hv z)
  obtain ⟨S,hc⟩ := hm.clock
  obtain ⟨L,G,d,dl,hl,hg⟩ := Mother.from_square hc s (k := 1) (n := 7)
    (by omega) (by decide) rfl (by intro t; rcases hm.orders t with h|h <;> omega)
  exact Mother.Five.no_factor dl hl hg

theorem second (h : Branch P Q H z 81 2 3 60 21 3 1 3 2 8) : False := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 60 21 3 1 3 2 8).corners 2 3 =
    [(0,[8,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,1,1,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 3 h.root_ne)
  rw [pow_one,hz] at ht
  have h₀ := Cover.positive_zero h
  apply impossible21 g (by decide) (by omega) _ ht
  intro t
  by_cases he : t = 0
  · subst t; omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  rcases hc with hc|hc <;> simp [hc.2] at hm <;> omega

end J2.TwoFortyThree
