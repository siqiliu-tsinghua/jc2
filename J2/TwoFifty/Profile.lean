module

public import J2.TwoHundred.Pairs
public import J2.Cover.Full

/-! # The two profiles of the degree ten column -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem profile {r : ℕ} (hr : r = 2 ∨ r = 4) (h : Branch P Q H z 50 r 5 40 10 5 1 10 4 6) :
    ∃ (U V W : Plane K) (f : Polynomial K) (J w t : K), Data r 5 10 4 10 6 U V W f J ∧
      TwoHundred.Positions f w t := by
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  rw [show (Sieve.Edge.mk 40 10 5 1 10 4 6).positive r 5 = [(0,[6,2])] by
    rcases hr with rfl|rfl <;> decide +kernel,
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

theorem octuple {r : ℕ} (hr : r = 2 ∨ r = 4) (h : Branch P Q H z 50 r 5 40 10 5 1 10 4 8) :
    ∃ (U V W : Plane K) (f : Polynomial K) (J w : K), Data r 5 10 4 10 6 U V W f J ∧
      w ≠ 0 ∧ f.rootMultiplicity 0 = 2 ∧ f.rootMultiplicity w = 8 := by
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  rw [show (Sieve.Edge.mk 40 10 5 1 10 4 8).positive r 5 = [(0,[8])] by
    rcases hr with rfl|rfl <;> decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 8 := by rw [← Opposite.masses_total,hm.2]; rfl
  obtain ⟨U,V,W,F,J,hd',hw,h₀,_⟩ := input_column h (γ := 6) rfl rfl
  exact ⟨U,V,W,F,J,z^5,hd',pow_ne_zero 5 h.root_ne,by rw [h₀,h.column_mass ho,hd],hw⟩

omit [CharZero K] [IsAlgClosed K] in
theorem exchange {r : ℕ} {f : Polynomial K} {J : K} (h : Data r 5 10 4 10 6 P Q H f J) :
    ∃ S, Residue.Table Q P S 50 (r*10) 6 := by
  have hm : MonicY Q 50 :=
    ⟨h.table.second.axis_of_level (by decide : 0 < (6:ℤ)),
      Double.monic_slice (γ := 6) (n := 5) (m := 10) (P := Q)
        (by rw [Level,dir_one]; exact h.table.second) h.second h.monic h.degree⟩
  exact Residue.table hm (by decide) (by decide) h.table.second h.table.first

end J2.TwoFifty
