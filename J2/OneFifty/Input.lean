module

public import J2.OneFifty.Endgame
public import J2.GD.Light

/-! # The order profile (2,6,2) and its two light centers -/

@[expose] public section
noncomputable section
namespace J2.OneFifty
open Polynomial Residue Poles

abbrev Input {K : Type*} [Field K] (P Q R : Plane K) (f : Polynomial K) (J : K) :=
  Data 2 3 10 4 10 6 P Q R f J

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {f : Polynomial K} {J z : K}

theorem profile (h : Branch P Q H z 50 2 3 40 10 5 1 10 4 6) :
    ∃ (U V W : Plane K) (f : Polynomial K) (J w t : K), Input U V W f J ∧
      w ≠ 0 ∧ t ≠ 0 ∧ t ≠ w ∧ f.rootMultiplicity 0 = 2 ∧
      f.rootMultiplicity w = 6 ∧ f.rootMultiplicity t = 2 := by
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  rw [show (Sieve.Edge.mk 40 10 5 1 10 4 6).positive 2 3 = [(0,[6,2])] by decide +kernel,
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
    ∃ U, Contact P z 4 5 1 U := by
  have hp : Starts (center z P) 4 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 20) (F := 30) (c := 4)
    hp (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  exact ⟨U,path.contact hs (weaken hb (by decide) (by decide))⟩

end J2.OneFifty
