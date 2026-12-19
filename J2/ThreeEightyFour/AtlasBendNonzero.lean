module

public import J2.ThreeEightyFour.AtlasBendRows
import J2.ThreeEightyFour.AtlasAxialExact

/-! # Nonvanishing after the second reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

theorem Bend.border_eq (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : border Y^2 = border F*border V := by
  simpa [sub_eq_zero] using congrArg border (u.det h)

variable [CharZero K]

theorem Bend.at_axis (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : (border Y).eval (-z) = 0 := by
  have hh := congrArg (Polynomial.eval (-z)) (u.border_eq h)
  simpa [h.f_at_axis] using hh

theorem Bend.nonzero (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : border Y ≠ 0 := by
  intro hz
  obtain ⟨U,hy⟩ := x_dvd hz
  have hd : x K^2 ∣ V := by
    apply x_pow_cancel h.f_nz
    rw [show F*V = Y^2-x K^3*D by linear_combination -u.det h,hy,mul_pow]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  obtain ⟨W,hv⟩ := hd
  have he : U^2-F*W = x K*D := by
    have hh := u.det h
    rw [hy,hv] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0 : x K ≠ 0))
    linear_combination hh
  have hu : (border U).eval (-z) = 0 := by
    have hh := congrArg (fun A => (border A).eval (-z)) he
    simpa [h.f_at_axis] using hh
  obtain ⟨T,p⟩ := h.near
  have hl : Top axisFour (subst (x K) T (lineAt z v κ ρ)) 0 := by
    apply p.chart.unit
    rw [border_at p.chart.origin,Polynomial.eval_comp,p.chart.value,border_line]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X]
    rw [show -z+(z-v) = -v by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero u.head.kn)) (neg_ne_zero.mpr h.data.raw.vn)
  apply h.axial_f_exact p
  have hh := congrArg (subst (x K) T) u.middle
  rw [hy,map_mul,map_mul,subst_x,map_add,map_mul] at hh
  have ht := (p.chart.uniform.bound.mul (p.chart.uniform.bound.mul (p.chart.vanish hu))).sub
    ((h.axial_n p).mono (by decide))
  rw [hh,add_sub_cancel_left] at ht
  exact strip_factor hl ht (by decide)

end J2.ThreeEightyFour.Atlas
