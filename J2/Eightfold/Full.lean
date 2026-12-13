module

public import J2.Eightfold.Many
public import J2.Eightfold.Sum
public import J2.Poles.ResidueCap
public import J2.Path.Crossing

/-! # Full columns of height 18 with one or two eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K} {γ : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem center_bound {n : ℤ} (h : Bound (axis 0) P n) (a : K) :
    Bound (axis 0) (center a P) n := by
  simpa only [center,shiftY,pow_zero,mul_one] using
    h.subst (bound_x K (axis 0)) (bound_shiftY (w := axis 0) (n := 0) (by simp [axis]) a)

theorem impossible18 (h : Data 2 3 3 2 18 γ P Q R f J) (hγ : 0 < γ)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : f.rootMultiplicity z = 8) : False := by
  have hr := noncancel18 h.toFace (h.table.forward 30) rfl rfl hz ho ht
  obtain ⟨U,V,W,g,hu,hv⟩ := h.bounds_of_residue (z := z) hγ (by decide)
    (by decide) (p := 5) (by decide) rfl (by omega) (by omega) hr
  have hm : Many 18 (center z U) (center z V) (f.comp (X+C z)) J := by
    refine ⟨g.toFace.translate z,?_,?_⟩
    · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,ht]
    intro a
    rw [order_comp h.monic.ne_zero (by simp)]
    exact ho _
  exact hm.impossible_small (by decide) (by decide) (by decide) (center_bound hu z) (center_bound hv z)

theorem exclude207 (h : Branch P Q H z 69 2 3 51 18 3 1 3 2 8) : False := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 51 18 3 1 3 2 8).corners 2 3 =
    [(0,[8,1,1,1,1,1,1,1,1,1]),(0,[8,8,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 3 h.root_ne)
  rw [pow_one,hz] at ht
  have h₀ := Cover.positive_zero h
  apply impossible18 g (by decide) (by omega) _ ht
  intro t
  by_cases he : t = 0
  · subst t; omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  rcases hc with hc|hc <;> simp [hc.2] at hm <;> omega

end J2.Eightfold
