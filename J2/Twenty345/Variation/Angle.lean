module

public import J2.Twenty345.Variation.Move

/-! # Translation above slope three halves making the first variation stationary -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B p q W : K[X]}
  {J u v a b c z : K} {P Q U V G H R : Plane K} {m i n : ℕ}

abbrev angle (m : ℕ) (P : Plane K) :=
  reindex (inward 3 2) (-((3:ℤ)*m)) 1 P

omit [CharZero K] in
theorem row (hp : Bound (inward 3 2) P (-((3:ℤ)*m))) (i j : ℕ) :
    (coeffX (angle m P) i).coeff j = entry (zoom 3 2 P) (i+3*m) j := by
  rw [coeffX_coeff,zoom_eq (m := 3*m) (by push_cast; exact hp),entry_pad]
  simp [angle]

omit [CharZero K] in
theorem second (hp : Bound (inward 3 2) P (-((3:ℤ)*6))) :
    (coeffX (angle 6 P) 2).natDegree ≤ 6 ∧
      (coeffX (angle 6 P) 2).coeff 6 = (coeffX P 1).coeff 6 := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [row (m := 6) hp,← slice_coeff,slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  rw [row (m := 6) hp,coeffX_coeff]
  exact entry_zoom 3 (by decide : 0 < 2) P 1 6

omit [CharZero K] in
theorem above (hp : Bound (inward 3 2) P (-((3:ℤ)*m))) (a : K) :
    angle m (subst (x K) (shiftY 2 a) P) = subst (x K) (shiftY 1 a) (angle m P) := by
  have hq := (hp.late_shift (by decide : 3 < 2*2) a).1
  have hs : (3:ℤ)*m = (↑(3*m:ℕ):ℤ) := by push_cast; rfl
  unfold angle
  norm_num at hq
  rw [hs] at hp hq ⊢
  apply mul_left_cancel₀ (pow_ne_zero (3*m) (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  erw [← zoom_eq hq,← show subst (x K) (shiftY 1 a) (x K^(3*m)) = x K^(3*m) by simp,
    ← map_mul,← zoom_eq hp]
  simp only [zoom,shiftY,subst_subst,subst_x,subst_y,map_add,map_mul,map_pow,subst_C]
  congr 2
  ring

theorem clean (h : Tie P Q 2 3 3 3 2)
    (he : localJac 10 15 P Q = MvPolynomial.C J*x K^21)
    (ha : (border (angle 6 P)).natDegree = 6) (hn : J ≠ 0) :
    ∃ b : K, coeffX (angle 6 (subst (x K) (shiftY 2 b) P)) 1 = 0 := by
  have hj : localJac 2 3 (angle 6 P) (angle 9 Q) = MvPolynomial.C (2*J) := by
    simpa [angle] using inward_source h.first h.second he
  have hp : (coeffX (angle 6 P) 1).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [row h.first]
    by_cases hh : j = 6
    · subst j; exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
    rw [← slice_coeff,slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  have h₀ := congrArg border hj
  rw [border_localJac,border_C] at h₀
  norm_num at h₀
  have h₁ := congrArg (fun W => coeffX W 1) hj
  rw [show MvPolynomial.C (2*J) = x K^0*vertical (C (2*J)) by simp,coeffX_x_vertical] at h₁
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁
  norm_num at h₁
  obtain ⟨c,hc⟩ := translation (J := 2*J) (B := border (angle 9 Q))
    (q := coeffX (angle 9 Q) 1) ha (by rw [map_mul]; linear_combination h₀) (by simp [hn]) hp
    (by linear_combination h₁)
  refine ⟨c,?_⟩
  rw [above h.first,first_shift _ _ (by decide)]
  exact hc

end J2.Twenty345.Variation
