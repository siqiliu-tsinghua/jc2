module

public import J2.TwoFifty.Profile
public import J2.Residue.Select

/-! # The sharp swapped coefficient shared by the sextuple and octuple corners -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R S : Plane K}
    {f : Polynomial K} {J z : K}

abbrev Four (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 4 5 10 4 10 6 P Q R f J

theorem light (h : Four P Q R f J) (hz : f.rootMultiplicity z = 2) (n : ℕ) :
    ∃ U, PowerContact n P z (4*2) 5 1 U := by
  have hp : Starts (center z P) (4*2) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 40) (F := 50) (c := 4)
    hp (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  exact ⟨_,path.powerContact hs (weaken (v := 1) hb (by decide) (by decide))⟩

theorem sharp (h : Four P Q R f J) (t : Table Q (P^2) S 50 (40*2) 6)
    (he : entry S 31 49 ≠ 0) : ∃ U V W, Four U V W f J ∧ Level (dir 1 1) U 40 := by
  obtain ⟨_,h'⟩ := exchange h
  obtain ⟨V,U,⟨W,hw⟩,hv⟩ := h'.power_lower t (E := 50) (F := 40)
    (G := 250) (H := 200) (d := 155) (l := 1) (k := 6)
    (by decide) h.source.swap (by decide) rfl rfl (by decide) he rfl (by decide) rfl
    (fun V U => ∃ W, Four U V W f J) ⟨R,h⟩
    (by rintro V U a z ha ha' ⟨T,ht⟩; exact ⟨_,ht.shear (by omega) ha' z⟩)
    (by decide) le_rfl (by rw [Level,dir_one]; exact h.table.second)
  refine ⟨U,V,W,hw,hw.source.swap.partner_level hv (by decide) ?_ (by decide)⟩
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,hw.second]
  have hn := leadingCoeff_ne_zero.mpr (hw.monic.pow 5).ne_zero
  rw [← coeff_natDegree,natDegree_pow,hw.degree] at hn
  exact hn

theorem sharpen {k : ℕ} (h : Four P Q R f J) (hz : f.rootMultiplicity z = k)
    (hk : 0 < k) (hk' : k < 10) (hl : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 2)
    (hs : Value (center z Q) ((center z P)^2) (5*k) 250 31 0 → False) :
    ∃ U V W, Four U V W f J ∧ Level (dir 1 1) U 40 := by
  obtain ⟨_,ht⟩ := exchange h
  obtain ⟨S,hS⟩ := table (n := 40*2) ht.monic (by decide) (by decide) ht.first
    ((ht.second.pow 2).mono (by decide))
  refine sharp h hS ?_
  intro he
  apply hs
  have hu (w : K) : (border Q).rootMultiplicity w = 5*f.rootMultiplicity w := by
    rw [h.second,order_pow h.monic.ne_zero]
  have hv := (hS.forward 250).select_power (i := 31) (z := z) (k := 5*k)
    (by rw [hu,hz]) (by omega) (by omega) (by decide) (h.source.swap.power 2) (by
      intro t hn _
      rw [hu]
      have := hl t hn
      norm_num
      omega)
  rw [map_pow] at hv
  exact he ▸ hv

end J2.TwoFifty
