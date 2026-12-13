module

public import J2.Approx.Other
public import J2.TwoHundred.Cube
public import J2.Poles.Split

/-! # The profile (2,6,2) and the light-center criterion on the fourth power -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Poles

abbrev Input {K : Type*} [Field K] (P Q R : Plane K) (f : Polynomial K) (J : K) :=
  Data 3 4 10 4 10 6 P Q R f J

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {f : Polynomial K} {J z : K}

theorem profile (h : Branch P Q H z 50 3 4 40 10 5 1 10 4 6) :
    ∃ (U V W : Plane K) (f : Polynomial K) (J w t : K), Input U V W f J ∧
      w ≠ 0 ∧ t ≠ 0 ∧ t ≠ w ∧ f.rootMultiplicity 0 = 2 ∧
      f.rootMultiplicity w = 6 ∧ f.rootMultiplicity t = 2 := by
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  rw [show (Sieve.Edge.mk 40 10 5 1 10 4 6).positive 3 4 = [(0,[6,2])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 8 := by rw [← Opposite.masses_total,hm.2]; rfl
  obtain ⟨t,_,ht⟩ := (Opposite.masses_mem (a := 2) L).mp (by simp [hm.2])
  have ht₀ : t ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero ho.orbits.nz] at ht
    omega
  have ht' : t ≠ z^5 := fun he => by rw [he,hz] at ht; omega
  obtain ⟨U,V,W,F,J,hd',hw,h₀,hf⟩ := input_column h (γ := 6) rfl rfl
  have hc := h.column_positions ho
  refine ⟨U,V,W,F,J,z^5,t,hd',pow_ne_zero 5 h.root_ne,ht₀,ht',?_,hw,?_⟩
  · rw [h₀,h.column_mass ho,hd]
  · change F = GD.unitLeading (col H) at hf
    rw [hf,hc.order ht₀,pow_one,ht]

theorem light (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2) :
    ∃ U, PowerContact 3 P z (3*2) 5 1 U := by
  have hp : Starts (center z P) (3*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  have hq : Starts (center z Q) (4*2) := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,hz])
  apply PowerContact.of_partner hp hq (c := 4) (E := 40) (F := 30) (J := -J)
    _ (neg_ne_zero.mpr h.jn) rfl rfl (by decide) (by decide) (by decide +kernel)
  have hh := h.centered z
  norm_num [localJac] at hh ⊢
  linear_combination -hh

end J2.TwoHundred
