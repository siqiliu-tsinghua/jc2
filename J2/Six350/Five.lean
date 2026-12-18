module

public import J2.Six350.Vanish
public import J2.Six350.Triple
public import J2.Six350.Tests

/-! # The coefficient of order five in the 8/5 power excludes type 5 to 7 -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : K[X]} {z J : K}

theorem five_residue (h : Face 5 7 14 7 6 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hv : Value (center z Q) (center z (P^3)) 21 600 115 0) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced (a := 23) (b := 5)
    (by decide +kernel) (by decide) rfl
  have ht := t.endForm g path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := (hv.power_path (by decide) path).leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 3) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  obtain ⟨f,g,hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 7) rfl
  exact hh.swapped_nonzero (j := 1) (i := 3) Tests.Five.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) (hr.trans (zero_mul _))

theorem five (b : Branch P Q H z 50 5 7 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,p⟩ := profile (by decide) b
  have hv := sextuple (i := 82) (j := 404) (by decide) h p
  obtain ⟨U,V,H,z,path,l⟩ := triple (a := 1) (d := 14) (e := 7)
    (by decide) (by decide +kernel) h p
  exact l.nonzero (j := 115) (hv.power_path (by decide) path) (by decide) (by decide)
    (by decide) rfl (by decide) five_residue

end J2.Six350
