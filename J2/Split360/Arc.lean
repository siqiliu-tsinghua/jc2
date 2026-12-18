module

public import J2.Split360.Shallow

/-! # Nonvanishing of the coefficient at the first light shift -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem cancel (hp : Light.Deep 3 45 (translateY p P)) (hd : X^3 ∣ p) :
    Light.Deep 3 45 P := by
  have hw : x K^3 ∣ x K^3*y K - along p := by
    have hh := map_dvd along hd
    rw [map_pow,along_X] at hh
    exact dvd_sub (dvd_mul_right _ _) hh
  have hx := hp.subst_dvd (dvd_refl _) hw
  rw [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,sub_add_cancel] at hx
  exact deep_of_zoom (by simpa [zoom] using hx)

omit [IsAlgClosed K] in
theorem nonzero (hp : Light.Deep 3 45 (translateY p P)) (he : p.eval 0 = 0)
    (hn : (border P).coeff 15 ≠ 0)
    (h₁ : entry P 1 14 = 0) (hx : ¬ Light.Deep 3 45 P) :
    entry P 2 14 ≠ 0 := by
  have h₀ := X_pow_dvd_iff.mp (hp.row (i := 3) (j := 14) rfl.le)
  have ht := h₀ 1 (by decide)
  rw [slice_coeff,← coeffX_coeff,translateY_first he,coeff_add,coeffX_coeff,h₁,zero_add,
    coeff_C_mul,coeff_derivative] at ht
  have ha : p.coeff 1 = 0 := (mul_eq_zero.mp ht).resolve_right (by norm_num [hn])
  intro hv
  have hh := h₀ 2 (by decide)
  rw [slice_coeff] at hh
  have h₂ := congrArg (fun f : K[X] => f.coeff 14) (translateY_second he P)
  norm_num [coeff_add,coeff_ofNat_mul,coeff_C_mul,ha,coeff_derivative,coeffX_coeff,hv,hh,mul_assoc] at h₂
  have hb := h₂.resolve_right hn
  apply hx (cancel hp (X_pow_dvd_iff.mpr ?_))
  intro i hi
  interval_cases i
  · rwa [coeff_zero_eq_eval_zero]
  · exact ha
  exact hb

theorem Board.light_value (h : Board P Q T b e u v J) :
    let R := center e (topY 45 (MvPolynomial.C u*P))
    (border R).coeff 15 ≠ 0 ∧ entry R 2 14 ≠ 0 := by
  have hf := h.chart
  have hm : (shape b e^5).rootMultiplicity e = 5 := by
    rw [← h.mother,GD.unit_order h.horizontal.ne,h.simple]
  have hz : (shape b e^5).rootMultiplicity 0 = 35 := by
    rw [← h.mother,GD.unit_order h.horizontal.ne,h.horizontal.order_zero h.centered]
  obtain ⟨p,he,hp,_⟩ := arc15 hf hz hm
  have hn := hf.monic.ne_zero
  have ht := coeff_natTrailingDegree_ne_zero.mpr
    (mt comp_X_add_C_eq_zero_iff.mp (pow_ne_zero 3 hn) :
      ((shape b e^5)^3).comp (X+C e) ≠ 0)
  rw [← rootMultiplicity_eq_natTrailingDegree,order_pow hn,hm] at ht
  dsimp only
  have hj : (border (center e (topY 45 (MvPolynomial.C u*P)))).coeff 15 ≠ 0 := by
    rw [border_center,hf.first];exact ht
  refine ⟨hj,nonzero (p := p-C e) ?_ (by simp [he]) hj (h.shallow.1 1 14 (by decide)) h.shallow.2⟩
  simp only [translateY,center,subst_subst,subst_x,map_add,subst_y,subst_C,map_sub,along_C,
    add_assoc,sub_add_cancel] at hp ⊢
  exact hp

end J2.Split360
