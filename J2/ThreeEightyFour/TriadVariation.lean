module

public import J2.ThreeEightyFour.TriadEstimate
public import J2.TwoTwentyEight.SevenVariation
public import J2.Poles.Forced
public import J2.Sixfold.Shift
public import J2.Poles.MonicChart

/-! # The second row at the fivefold corner is an infinitesimal translation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem line_coeff {n : ℕ} (hp : Bound (inward 3 2) P (-(n:ℤ))) (i j : ℕ) :
    (coeffX (reindex (inward 3 2) (-(n:ℤ)) 1 P) i).coeff j =
      entry (zoom 3 2 P) (i+n) j := by
  rw [coeffX_coeff,zoom_eq hp,← slice_coeff (P := x K^n*_),
    slice_x_pow_mul,coeff_X_pow_mul,slice_coeff]
  rfl

omit [CharZero K] [IsAlgClosed K] in
theorem small_line (hp : Bound (inward 3 2) P (-45)) :
    (coeffX (reindex (inward 3 2) (-45) 1 P) 1).natDegree ≤ 14 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  erw [line_coeff (n := 45) hp]
  by_cases h : j = 15
  · subst j
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  rw [← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

omit [IsAlgClosed K] in
theorem angular (ha : A.natDegree = 15) (hd : f.natDegree ≤ 14)
    (hL : 3*A*derivative B-4*derivative A*B = C J) (hn : J ≠ 0)
    (h : 2*f*derivative B-4*derivative f*B+3*A*derivative g-3*derivative A*g = 0) :
    ∃ u : K, f = C u*derivative A := by
  obtain ⟨H,c,hH,h₁,_⟩ := GD.consecutive_variation (m := 3)
    (A := A) (B := B) (a := f) (b := g) (L := J) (by omega) (by norm_num; exact hL)
    hn (by norm_num; exact h) (by omega)
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, H = C u+C v*X+C w*X^2 := by
    refine ⟨H.coeff 0,H.coeff 1,H.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hl : A.coeff 15 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e; rw [e,natDegree_zero] at ha; omega)
  have hw := TwoTwentyEight.variation_coeff h₁ 15
  norm_num [coeff_eq_zero_of_natDegree_lt (show f.natDegree < 16 by omega),
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < 16 by omega),
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < 17 by omega),hl] at hw
  subst w
  have hv := TwoTwentyEight.variation_coeff h₁ 14
  norm_num [coeff_eq_zero_of_natDegree_lt (show f.natDegree < 15 by omega),
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < 16 by omega),hl] at hv
  subst v
  refine ⟨u,?_⟩
  simp only [map_zero,zero_mul,add_zero,derivative_C,sub_zero,mul_assoc] at h₁
  exact mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0) h₁

omit [IsAlgClosed K] in
theorem angular_first (hp : Starts P 15) (hu : Bound (inward 3 2) P (-45))
    (hv : Bound (inward 3 2) Q (-60))
    (hj : localJac 24 32 P Q = MvPolynomial.C J*x K^51) (hn : J ≠ 0) :
    let R := reindex (inward 3 2) (-45) 1 P
    (border R).natDegree = 15 ∧ ∃ u, first R = C u*derivative (border R) := by
  let R := reindex (inward 3 2) (-45) 1 P
  let S := reindex (inward 3 2) (-60) 1 Q
  have he : localJac 3 4 R S = x K^0 * vertical (C (2*J)) := by
    have ht := inward_source hu hv hj
    norm_num [R,S] at ht ⊢
    exact ht
  have hd : (border R).natDegree = 15 :=
    hp.column_degree (by decide : 0 < 3) (by decide : 0 < 2) hu
  refine ⟨hd,?_⟩
  have h₁ : first R = coeffX R 1 := by ext i; rw [LightJet.coeff,coeffX_coeff]
  rw [h₁]
  apply angular (B := border S) (g := coeffX S 1) (J := 2*J) hd (small_line hu) _
    (mul_ne_zero (by norm_num) hn)
  · have hx := congrArg (fun U => coeffX U 1) he
    rw [coeffX_x_vertical] at hx
    simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      coeffX_dy,coeffX_radial] at hx
    norm_num at hx
    linear_combination hx
  have hx := congrArg border he
  rw [border_localJac,pow_zero,one_mul,border_vertical] at hx
  norm_num at hx ⊢
  linear_combination hx

end J2.ThreeEightyFour.Triad
