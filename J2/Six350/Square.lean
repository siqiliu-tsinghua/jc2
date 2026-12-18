module

public import J2.Six350.Triple
public import J2.Six350.Tests
public import J2.GD.Approximate

/-! # Two incompatible conditions at a triple point of type 2 to 7 -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q S : Plane K} {f : K[X]} {z J : K}

theorem terminal_tie (h : Chart P Q 2 7 2 5 3) : Tie P Q 2 7 3 1 2 := by
  obtain ⟨_,_,path,_,ht⟩ := h.forced (a := 1) (b := 2)
    (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ht

theorem two_residue (h : Face 2 7 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hv : Value (center z Q) (center z (P^5)) 21 600 5 0) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have g := h.chart hz (by decide)
  have t := terminal_tie g
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 5) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  obtain ⟨f,g,hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 13) rfl
  exact hh.swapped_nonzero (j := 1) (i := 5) Tests.Two.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) (hr.trans (zero_mul _))

theorem no_square (h : Face 2 7 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hs : x K^3 ∣ P-S^2) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have g := h.chart hz (by decide)
  have t := terminal_tie g
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨f,g',hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 13) rfl
  have hd : x K^3 ∣ center z P-(center z S)^2 := by
    simpa only [center,map_pow,map_sub,subst_x] using map_dvd (center z) hs
  obtain ⟨l,hl,hl'⟩ := GD.root_approximation hh.small g.first t.first t.coprime t.ap t.bp
    (by decide) (by decide) hh.unit (d := 2) (by decide) (by decide) (by decide) hd
  have hv := hh.jet_nonzero (m := 3) (n := 10) (p := 23) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl (by omega) Tests.Root.test
  exact hv (coeff_eq_zero_of_natDegree_lt (by omega))

end J2.Six350
