module

public import J2.Six350.Vanish

/-! # Lowering the partner level by the sharp quintic trace -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R S : Plane K} {f : K[X]} {z J w t : K}

abbrev Two (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 2 7 10 4 10 6 P Q R f J

theorem light (h : Two P Q R f J) (hz : f.rootMultiplicity z = 2) :
    ∃ U, PowerContact 2 P z (2*2) 5 1 U := by
  have hp : Starts (center z P) (2*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 20) (F := 70) (c := 4)
    hp (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  exact ⟨_,path.powerContact hs (weaken (v := 1) hb (by decide) (by decide))⟩

theorem sharp (h : Two P Q R f J) (t : Table Q (P^5) S 70 (20*5) 6)
    (he : entry S 31 69 ≠ 0) : ∃ U V W, Two U V W f J ∧ Level (dir 1 1) U 20 := by
  obtain ⟨_,h'⟩ := exchange h
  obtain ⟨V,U,⟨W,hw⟩,hv⟩ := h'.power_lower t (E := 70) (F := 20)
    (G := 350) (H := 100) (d := 155) (l := 1) (k := 6)
    (by decide) h.source.swap (by decide) rfl rfl (by decide) he rfl (by decide) rfl
    (fun V U => ∃ W, Two U V W f J) ⟨R,h⟩
    (by rintro V U a z ha ha' ⟨T,ht⟩; exact ⟨_,ht.shear (by omega) ha' z⟩)
    (by decide) le_rfl (by rw [Level,dir_one]; exact h.table.second)
  refine ⟨U,V,W,hw,hw.source.swap.partner_level hv (by decide) ?_ (by decide)⟩
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,hw.second]
  have hn := leadingCoeff_ne_zero.mpr (hw.monic.pow 7).ne_zero
  rw [← coeff_natDegree,natDegree_pow,hw.degree] at hn
  exact hn

theorem sharpen (h : Two P Q R f J) (p : TwoHundred.Positions f w t)
    (hs : Value (center w Q) ((center w P)^5) 42 500 31 0 → False) :
    ∃ U V W, Two U V W f J ∧ Level (dir 1 1) U 20 := by
  obtain ⟨_,ht⟩ := exchange h
  obtain ⟨S,hS⟩ := table (n := 20*5) ht.monic (by decide) (by decide) ht.first
    ((ht.second.pow 5).mono (by decide))
  exact sharp h hS (fun he => hs (isolate h p (by decide) (by decide)
    ⟨_,S,hS.forward 500,he⟩))

end J2.Six350
