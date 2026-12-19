module

public import J2.ThreeEightyFour.AtlasQuadraticRows
import J2.Residue.Lead

/-! # A second change of the determinantal presentation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}


def lineAt (z v κ ρ : K) := C (-κ⁻¹)*(y K+C (z-v))+C ρ*x K

theorem border_line (z v κ ρ : K) : border (lineAt z v κ ρ) =
    Polynomial.C (-κ⁻¹)*(Polynomial.X + Polynomial.C (z-v)) := by
  simp [lineAt]

theorem line_bound (z v κ ρ : K) : Bound (dir 1 1) (lineAt z v κ ρ) 1 :=
  (((bound_y K _).add ((bound_C _ _).mono (by decide))).C_mul _).add
    ((bound_x K _).C_mul _)

theorem line_constant (z v κ ρ : K) :
    band hor 0 (lineAt z v κ ρ) = Polynomial.C (-κ⁻¹*(z-v)) := by
  rw [lineAt,map_add,band_C,map_add,band_lower (bound_y K hor) (by decide),
    band_lower ((bound_x K hor).C_mul _) (by decide),add_zero,zero_add,map_mul]
  change _ * col (face hor 0 _) = _
  rw [(isWeightedHomogeneous_C hor _).weightedHomogeneousComponent_same,col_C]

structure Bend (N F M Y V : Plane K) (z v κ ρ : K) : Prop where
  head : Crown N F z v κ
  middle : x K*Y = N+lineAt z v κ ρ*F
  bottom : x K^2*V = M+2*(lineAt z v κ ρ*N)+lineAt z v κ ρ^2*F

theorem Crown.pad (h : Crown N F z v κ) (ρ : K) : x K ∣ N+lineAt z v κ ρ*F := by
  apply x_dvd
  rw [map_add,map_mul,h.quintic,border_line,h.quartic,baseTriple]
  have he : Polynomial.C κ⁻¹*Polynomial.C κ = 1 := by
    rw [← map_mul,inv_mul_cancel₀ h.kn,map_one]
  rw [map_neg]
  linear_combination -Polynomial.C κ*(basePair z)^2*(Polynomial.X+Polynomial.C (z-v))*he

theorem bend_det (N F M R : Plane K) :
    (N+R*F)^2-F*(M+2*(R*N)+R^2*F) = N^2-F*M := by ring

theorem Reduced.bend (h : Reduced P Q S I M D N F z v d e) (hh : Crown N F z v κ) (ρ : K) :
    ∃ Y V, Bend N F M Y V z v κ ρ := by
  obtain ⟨Y,hy⟩ := hh.pad ρ
  have ht : x K^2 ∣ M+2*(lineAt z v κ ρ*N)+lineAt z v κ ρ^2*F := by
    have hn : border F ≠ 0 := by rw [hh.quartic]
                                 exact pow_ne_zero _ (mul_ne_zero
                                   (Polynomial.C_ne_zero.mpr hh.kn) (pair_ne _))
    apply x_pow_cancel hn
    have he := bend_det N F M (lineAt z v κ ρ)
    rw [hy,h.det,mul_pow] at he
    rw [show F*(M+2*(lineAt z v κ ρ*N)+lineAt z v κ ρ^2*F) = x K^2*Y^2-x K^5*D by linear_combination -he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  obtain ⟨V,hv⟩ := ht
  exact ⟨Y,V,hh,hy.symm,hv.symm⟩

theorem Bend.det (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) : Y^2-F*V = x K^3*D := by
  have he := bend_det N F M (lineAt z v κ ρ)
  rw [h.det,← u.middle,← u.bottom] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0 : x K ≠ 0))
  linear_combination he

theorem Bend.shift (u : Bend N F M Y V z v κ ρ) (t : K) :
    Bend N F M (Y+C t*F) (V+2*(C t*Y)+C t^2*F) z v κ (ρ+t) := by
  have hr : lineAt z v κ (ρ+t) = lineAt z v κ ρ+C t*x K := by
    rw [lineAt,lineAt,map_add]; ring
  refine ⟨u.head,?_,?_⟩
  · rw [hr]
    linear_combination u.middle
  · rw [hr]
    linear_combination u.bottom + 2*C t*x K*u.middle

end J2.ThreeEightyFour.Atlas
