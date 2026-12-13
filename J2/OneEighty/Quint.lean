module

public import J2.OneEighty.QuintPole

/-! # Excluding the 28/8 quintuple branch of (144,180) -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
  {J z : K} {f : Polynomial K}

namespace Data

variable (h : Data 5 P Q R f J)
include h

theorem top (hl : Level (dir 1 1) Q 40) :
    Top (dir 1 1) Q (↑(2*20:ℕ)) ∧
    (faceCol (dir 1 1) (↑(2*20:ℕ)) Q).natDegree = 2*20 := by
  have hv := h.outer.2.1.vertex
  refine ⟨top_of_mem (by simpa [Level] using hl) hv (by simp [wt_idx]),?_⟩
  simpa using hl.faceCol_degree hv (by decide) (by decide)

theorem last (hl : Level (dir 1 1) Q 40) : False := by
  have step (b : K) : Data 5 (tilt b P) (tilt b Q) (tilt b R) f J :=
    h.shear (by decide : 0 < 1) (by decide) b
  have hlevel (b : K) : Level (dir 1 1) (tilt b Q) 40 := hl.tilt (by decide) b
  obtain ⟨b,d,_,hr⟩ := two_rims (n := 16) (by decide) (by decide) (h.top hl).2
    (Q := P) (fun b => ⟨((step b).top (hlevel b)).1,(step b).outer.2.1.orders,
      (step b).outer.1,(step b).outer.2.2⟩)
  obtain ⟨a,ha⟩ := top_exists (dir 1 1) (step b).outer.2.2
  have hh := (step b).outer.1 (by decide) (by decide) ((step b).top (hlevel b)).1 ha
  rw [dir_zero] at hh
  exact (step b).clash (ha.bound.mono (by rw [dir_one]; omega)) hr

theorem impossible : False := by
  let A := fun V => ∃ U W, Data 5 U V W f J
  have step : ∀ ⦃V l⦄ (b : K), A V → 0 < l → l ≤ 5 → A (subst (x K) (shiftY l b) V) := by
    rintro V l b ⟨U,W,g⟩ hl hu
    exact ⟨_,_,g.shear hl hu b⟩
  obtain ⟨V,⟨U,W,g⟩,hv⟩ := Poles.OuterWitness.lower (m := 40) (E := 20)
    (by decide) (by decide) A (by rintro V ⟨U,W,g⟩; exact g.witness) step
    (show A Q from ⟨P,R,h⟩) (by decide : 1 ≤ 5) (by decide) h.table.second
  exact g.last hv

end Data

theorem exclude (h : Branch P Q H z 36 4 5 28 8 4 1 4 3 5) : False := by
  obtain ⟨U,V,W,F,j,g⟩ := input h
  exact g.impossible

end J2.OneEighty.Quint
