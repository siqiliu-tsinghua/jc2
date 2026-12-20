module

public import J2.Residue.Two

/-! # Isolating the residue of a heavy root, including a root at zero -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R : Plane K} {m k N i E F : ℕ} {c : ℤ} {z : K}

omit [CharZero K] in
/-- Isolate one pole after proving local vanishing at every other pole. -/
theorem Piece.select_custom (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity z = k) (hk : 0 < k) (hm : k < m)
    (hi : i < N)
    (hs : ∀ t, t ≠ z → 0 < (border B).rootMultiplicity t →
      ∀ w, Value (center t P) (center t Q) ((border B).rootMultiplicity t) N i w → w = 0) :
    Value (center z P) (center z Q) k N i (entry R i (m-1)) := by
  have h' : Piece P Q B R (1*m) N := by simpa
  obtain ⟨g,U,V,v,hg,_,hn,hf,hw,hU,hv,he⟩ := h'.at_root (f := border B) (pow_one _).symm
    h.monic.border_monic h.monic.border_degree hz (by decide) hk hm (by omega : i < N)
  simp only [one_mul,pow_one] at hw hU hv he
  have hh : entry V i (m-k-1) = 0 := by
    by_contra hx
    obtain ⟨t,l,W,T,hl,_,ha,ht,hW,hT,h₀⟩ := hw.local_pole (by omega) (by omega : i < N) hx
    rw [hU] at ha
    have hne : t ≠ z := by
      rintro rfl
      rw [rootMultiplicity_eq_zero hn] at ha
      omega
    have ho : (border B).rootMultiplicity t = l := by
      rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hg.ne_zero),
        rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hne]),zero_add,ha]
    apply h₀
    apply hs t hne (by omega)
    rw [ho]
    exact ⟨_,_,hW,hT,rfl⟩
  rwa [he,hh,add_zero]

/-- All other roots of the selected denominator fail the pole inequality.
Orders are tested separately, so a large collection of small roots is allowed. -/
theorem Piece.select_power (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity z = k) (hk : 0 < k) (hm : k < m)
    (hi : i+2*E < N) (hj : PowerSource P Q E F c)
    (hs : ∀ t, t ≠ z → 0 < (border B).rootMultiplicity t →
      c*(border B).rootMultiplicity t ≤ E ∧ ((E:ℤ)+i-F)*(border B).rootMultiplicity t < E) :
    Value (center z P) (center z Q) k N i (entry R i (m-1)) := by
  refine h.select_custom hz hk hm (by omega) ?_
  rintro t hne hl w ⟨_,_,hW,hT,hw⟩
  obtain ⟨hc,hd⟩ := hs t hne hl
  by_contra hx
  exact hd.not_ge (hW.power_weight hl hT hi (hw.trans_ne hx) (hj.centered t) hc)

theorem Piece.select (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity z = k) (hk : 0 < k) (hm : k < m)
    (hi : i+2*E < N) (hj : Source P Q E F c)
    (hs : ∀ t, t ≠ z → 0 < (border B).rootMultiplicity t →
      c*(border B).rootMultiplicity t ≤ E ∧ ((E:ℤ)+i-F)*(border B).rootMultiplicity t < E) :
    Value (center z P) (center z Q) k N i (entry R i (m-1)) := by
  exact h.select_power hz hk hm hi hj.single hs

theorem Piece.select_zero (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < m)
    (hi : i+2*E < N) (hj : Source P Q E F c)
    (hs : ∀ t, t ≠ 0 → 0 < (border B).rootMultiplicity t →
      c*(border B).rootMultiplicity t ≤ E ∧ ((E:ℤ)+i-F)*(border B).rootMultiplicity t < E) :
    Value P Q k N i (entry R i (m-1)) := by
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using h.select hz hk hm hi hj hs

end J2.Residue
