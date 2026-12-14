module

public import J2.FiveQuad.Angle

/-! # The parameter shift preserves the full table and the cyclic character -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {w : K}

theorem character (h : Grid P 2 5 m) : Cover.Character 13 5 m P := by
  intro t ht
  have hn : t ≠ 0 := by intro he; simp [he] at ht
  ext e
  rw [← idx_eta e]
  change entry _ _ _ = entry _ _ _
  rw [entry_dilate]
  by_cases he : entry P (e 0) (e 1) = 0
  · rw [he,mul_zero]
  rw [entry,idx_eta] at he
  have hg := h e (MvPolynomial.mem_support_iff.mpr he)
  have hm : e 0+13*e 1 ≡ m [MOD 5] := by
    rw [Nat.modEq_iff_dvd]
    norm_num at hg ⊢
    omega
  rw [← pow_mul,← pow_add,Cover.unity ht hm,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]

theorem transport (hp : Cover.Character 13 5 26 P) (hq : Cover.Character 13 5 m Q)
    (he : 26+i ≡ m+13 [MOD 5]) (hz : z ≠ 0) (hw : w^5 = z^5)
    (hv : Value (center w P) (center w Q) 2 128 i v) :
    Value (center z P) (center z Q) 2 128 i v := by
  have hd : (w/z)^5 = 1 := by rw [div_pow,hw,div_self (pow_ne_zero _ hz)]
  let t := (w/z)^2
  have ht : t^5 = 1 := by unfold t; rw [← pow_mul,mul_comm,pow_mul,hd,one_pow]
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  have htw : t^13*z = w := by
    unfold t
    rw [← pow_mul,Cover.unity hd (show 2*13 ≡ 1 [MOD 5] by decide),pow_one,div_mul_cancel₀ _ hz]
  have hi : (t^m)⁻¹*t^i = (t^26)⁻¹*t^13 := by
    have heq := Cover.unity ht he
    rw [pow_add,pow_add] at heq
    rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn),
      mul_comm _ (t^26),mul_comm _ (t^m)]
    exact heq
  rw [← htw] at hv
  have hh := hv.scale (by decide) (pow_ne_zero _ hn) (inv_ne_zero (pow_ne_zero _ hn)) hi
  rwa [scale_center,scale_center,hp t ht,hq t ht] at hh

theorem spectral_jac (Q : Plane K) (n : ℕ) (d : K) (F : ℤ) :
    localJac n F (spectral n d P) Q = localJac n F P Q := by
  have h : radial n (x K^n) = 0 := by
    rw [radial,Int.cast_natCast,scaled_diff_pow,MvPolynomial.pderiv_X_self,mul_one,sub_self]
  have hx : radial n (spectral n d P) = radial n P := by
    simp only [spectral,radial,map_add,MvPolynomial.pderiv_C_mul]
    unfold radial at h
    linear_combination MvPolynomial.C d*h
  rw [localJac,hx,localJac,spectral,map_add,MvPolynomial.pderiv_C_mul]
  simp [x]

theorem spectral_grid (h : Grid P 2 5 m) (d : K) : Grid (spectral m d P) 2 5 m := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hl|hr
  · exact h _ hl
  simpa using ((grid_C d 2 5).mul ((grid_x K 2 5).pow m)) _ hr

theorem parameter (h : Data 2 3 13 8 26 3 P Q R f J) (d : K) :
    ∃ T, Data 2 3 13 8 26 3 (spectral 26 d P) Q T f J := by
  have hf : Face 2 3 13 8 26 (spectral 26 d P) Q f J :=
    ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
      by rw [spectral_border (by decide),h.first],h.second,h.jn,
      by rw [spectral_jac]; exact h.equation⟩
  have hp : Bound (dir 1 ↑(3:ℕ)) (spectral 26 d P) (↑(2*26:ℕ)*↑(3:ℕ)) :=
    h.table.first.add ((((bound_x K _).pow 26).C_mul _).mono (by decide))
  have hm : MonicY (spectral 26 d P) (2*26) := by
    refine ⟨hp.axis_of_level (by decide),?_⟩
    rw [hp.slice_corner,spectral_border (by decide),h.table.monic.border_top,map_one]
  obtain ⟨T,ht⟩ := table hm (by decide) (by decide : 0 < 3) hp h.table.second
  exact ⟨T,hf.withTable ht⟩

end J2.FiveQuad
