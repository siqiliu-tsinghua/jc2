module

public import J2.FourLights.Signal
public import J2.Residue.FirstVariation
public import J2.GD.TerminalGap

/-! # A simple root excludes the first resonance of the octuple angle -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

open CommonRow

/-- Any of the four simple roots detects the first nonzero row
of the uncorrected difference of powers. -/
theorem Site.gap (h : Site P Q f J) : x K^6 ∣ Q^2-P^3 := by
  have hc : CommonRow.Column 2 3 6 26 P Q f :=
    ⟨by decide,by decide,by decide,h.monic.ne_zero,
      ⟨0,by rw [h.root];decide,by rw [h.root,h.degree];decide⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.first]⟩,
      ⟨1,one_ne_zero,by rw [map_one,one_mul,h.second]⟩,J,h.jn,h.equation⟩
  obtain ⟨i,g,hg⟩ := hc.exists_first .base
  have hl := hc.law .base hg
  change First (Q^2-P^3) i g at hg
  have hv := hg.pos (by rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul,sub_self])
  suffices 6 ≤ i from (pow_dvd_pow _ this).trans (by obtain ⟨W,he,_⟩ := hg.eq;exact ⟨_,he⟩)
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hF
  have hd := h.degree
  rw [hF,natDegree_mul (pow_ne_zero _ X_ne_zero) (by intro he;exact hn (by rw [he,eval_zero])),
    natDegree_X_pow] at hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root F
    (degree_ne_of_natDegree_ne (n := 0) (by omega))
  have h₁ : f.rootMultiplicity z = 1 := by
    have hp := (rootMultiplicity_pos h.monic.ne_zero).mpr
      (show f.IsRoot z by rw [hF,IsRoot,eval_mul,show F.eval z = 0 from hz,mul_zero])
    exact Nat.le_antisymm (h.lights _ (by rintro rfl;exact hn hz)) hp
  by_contra hh
  have he := hl.orders (by omega) z
  rw [h₁] at he
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem row_entry (hp : Bound (inward 2 3) P (-((2:ℤ)*m))) (i j : ℕ) :
    (coeffX (focus 2 3 m P) i).coeff j = entry (zoom 2 3 P) (i+2*m) j := by
  rw [coeffX_coeff,zoom_eq (m := 2*m) (by simpa using hp),entry_pad]
  simp [focus]

omit [CharZero K] [IsAlgClosed K] in
theorem row_degree (hp : Bound (inward 2 3) P (-((2:ℤ)*m))) (hi : i+2*m < 2*(n+1)) :
    (coeffX (focus 2 3 m P) i).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [row_entry hp,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

/-- A term of degree 40 or higher in the first variation would
already be visible above the allowed degree of the difference. -/
theorem Site.small_gap (h : Site P Q f J) :
    (coeffX ((focus 2 3 24 Q)^2-(focus 2 3 16 P)^3) 1).natDegree ≤ 39 := by
  obtain ⟨W,hw⟩ := h.gap
  have he : x K^96*((focus 2 3 24 Q)^2-(focus 2 3 16 P)^3) = x K^18*zoom 2 3 W := by
    have hh := congrArg (zoom 2 3) hw
    have hp : zoom 2 3 P = x K^32*focus 2 3 16 P := by
      simpa [focus] using zoom_eq (m := 32) (a := 2) (b := 3) (P := P) (by simpa using h.tie.first)
    have hq : zoom 2 3 Q = x K^48*focus 2 3 24 Q := by
      simpa [focus] using zoom_eq (m := 48) (a := 2) (b := 3) (P := Q) (by simpa using h.tie.second)
    rw [map_sub,map_pow,map_pow,hp,hq,mul_pow,mul_pow,← pow_mul,← pow_mul (x K),
      map_mul,map_pow,show zoom 2 3 (x K) = x K^3 by simp [zoom],← pow_mul] at hh
    rw [mul_sub]
    exact hh
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,← entry_pad _ 1 _ 96,he,show 1+96 = 79+18 from rfl,entry_pad,
    ← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

end J2.FourLights
