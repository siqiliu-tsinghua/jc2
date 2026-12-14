module

public import J2.Eightfold.Local
public import J2.Eightfold.Five.Factor

/-! # Recognizing eightfold crossings and applying the square obstruction -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {J z a : K} {f : Polynomial K} {M B g : ℕ}

theorem mark (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (hb : 8 < B) (hu : B < 16 ∨ B = 18 ∨ B = 21)
    (hc : ((Sieve.Edge.mk M B 3 1 3 2 8).corners 2 3).all
      (fun t => t.2.all fun i => decide (i = 1 ∨ i = 8)) = true) :
    Mark B (GD.unitLeading (col H)) (z^3) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 3 h.root_ne)
  rw [pow_one,hz] at ht
  have h₀ := Cover.positive_zero h
  have hn : ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 8 := by
    intro t
    by_cases he : t = 0
    · subst t; omega
    rw [hh.order he,pow_one]
    by_cases hl : L.rootMultiplicity t ≤ 1
    · exact Or.inl hl
    have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
    have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
    have hx := of_decide_eq_true (List.all_eq_true.mp hp _ hm)
    omega
  refine ⟨hb,by omega,ht,hn,?_⟩
  rcases hu with hu|hu
  · right
    intro t he
    have hd := Cover.two_orders (GD.unit_monic h.col_ne).ne_zero he
    rw [GD.unit_degree h.col_ne,h.col_degree] at hd
    rcases hn t with ht'|ht' <;> omega
  exact Or.inl hu

theorem Mark.impossible (hs : Mark B f a) (g : Face 2 3 3 2 B P Q f J)
    (hp : Bound (axis 0) P 6) (hq : Bound (axis 0) Q 9) : False := by
  have hm : Many B (center a P) (center a Q) (f.comp (X+C a)) J := by
    refine ⟨g.translate a,?_,?_⟩
    · rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hs.here]
    intro t
    rw [order_comp g.monic.ne_zero (by simp)]
    exact hs.orders _
  have h₁ := center_bound hp a
  have h₂ := center_bound hq a
  rcases hs.rest with (h₃|h₃)|h₃
  · exact hm.impossible_small hs.size (by omega) (by rw [h₃]; decide) h₁ h₂
  · subst B
    have h₀ : (f.comp (X+C a)).rootMultiplicity (-a) = 1 := by
      rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,neg_add_cancel,hs.zero]
    obtain ⟨b,M,_,s,hd⟩ := hm.paired (by decide) (by decide) ⟨-a,h₀⟩ h₁ h₂
    obtain ⟨S,hc⟩ := hm.clock
    obtain ⟨L,G,d,dl,hl,hg⟩ := Mother.from_square hc s (k := 1) (n := 7)
      (by omega) (by decide) rfl (by intro t; rcases hm.orders t with h|h <;> omega)
    exact Mother.Five.no_factor dl hl hg
  have hc : Column (center a P) (center a Q) (f.comp (X+C a)) J := by
    refine ⟨hm.monic,hm.degree.symm ▸ hs.size,hm.origin,?_,hm.first,hm.second,hm.jn,hm.equation⟩
    intro t he
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    exact h₃ _ (by simpa)
  exact hc.impossible h₁ h₂

end J2.Eightfold
