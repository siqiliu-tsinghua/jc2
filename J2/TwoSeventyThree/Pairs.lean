module

public import J2.DoubleTests.Exclude
public import J2.DoubleTests.Probe
public import J2.Poles.DataLevel

/-! # Three moments at height ten and four moments at height thirteen -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open Polynomial Poles Residue DoubleTests

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R G : Plane K} {f : Polynomial K} {z J v : K} {i j l : ℕ}

theorem three_tests (h : Data 3 5 5 4 10 1 P Q R f J)
    (hs : Data.DoubleSide P 30 15 z) (hj : j < 3) : Test P Q 30 128 12 j := by
  by_cases ht : j < 2
  · exact low h.table h.source (by decide) (by decide) (by decide) (by decide)
      (L := 15) rfl (H := 25) rfl (by omega) _
  obtain rfl : j = 2 := by omega
  obtain ⟨S,t⟩ := h.table.power_table (by decide : 0 < 1) (by decide) (by decide) (quad_level z)
  have he := h.table.double_moment h.source (by decide) (by decide) rfl rfl (by decide)
    hs (by decide) (q := 10) rfl t
  rw [pow_one,one_mul] at t
  exact ⟨quadWeight z,0,by simp [quadWeight,sq],by omega,_,_,t.forward _,he⟩

theorem second (g : Routed P Q H z 3 5 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩) : False := by
  have r := roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 6) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.four_level (by decide) (.inl rfl) (by decide) (z := 0)
    (by omega) (by omega)
  obtain ⟨_,_,_,_,u,hs⟩ := h.double_side (by decide) (by decide) rfl
    (z := 0) (by omega) (by omega)
  exact r.exclude u.toFace rfl (by decide) (by decide) (by decide) (l := 3)
    (by decide) (by decide +kernel) (a := 12) (b := 5) (by decide) (.inl rfl)
    rfl rfl (i := 12) rfl (N := 128) (by decide) (by decide) (by decide)
    (fun _ hj => three_tests u hs hj)

theorem eighth (g : Routed P Q H z 2 3 78 13 78 13 13 2 13 11 2 ⟨78,13,[]⟩) : False := by
  have r := roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 15) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply r.exclude h.toFace rfl (by decide) (by decide) (by decide) (l := 4)
    (by decide) (by decide +kernel) (a := 6) (b := 1) (by decide) (.inr ⟨rfl,rfl,rfl⟩)
    rfl rfl (i := 18) rfl (N := 128) (by decide) (by decide) (by decide)
  intro j hj
  exact low h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 0) rfl (H := 0) rfl (by omega) _

end J2.TwoSeventyThree
