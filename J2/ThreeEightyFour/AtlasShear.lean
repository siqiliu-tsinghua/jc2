module

public import J2.ThreeEightyFour.AtlasScalars

/-! # Affine substitution on both leading forms -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

variable {ω : Weight}

theorem Cap.change (h : Cap ω P A Q) (hx : Cap ω H (ω 0) U) (hy : Cap ω T (ω 1) V)
    (c : K) : Cap ω (C c*subst H T P) A (C c*subst U V Q) := by
  refine ⟨(h.bound.subst hx.bound hy.bound).C_mul c,?_⟩
  rw [face_C_mul,h.bound.face_subst hx.bound hy.bound,h.head,hx.head,hy.head]

theorem Cap.replace (h : Cap ω P A Q) (he : Q = R) : Cap ω P A R := he ▸ h

def shear (a d z : K) := C a*x K-C (d/z)*y K
def push (a d z : K) := subst (shear a d z) (C d*y K)

theorem shear_total (a d z : K) :
    Cap (dir 1 1) (shear a d z) 1 (shear a d z) :=
  ⟨((tx K).bound.C_mul _).sub ((bound_y K _).C_mul _),
    (((isWeightedHomogeneous_X K (dir 1 1) 0).C_mul a).sub
      ((isWeightedHomogeneous_X K _ 1).C_mul (d/z))).weightedHomogeneousComponent_same⟩

theorem shear_axis (a d z : K) : Cap (axis 0) (shear a d z) 1 (C a*x K) := by
  have hx := (bound_x K (axis 0)).C_mul a
  have hy := (bound_y K (axis 0)).C_mul (d/z)
  refine ⟨hx.sub (hy.mono (by decide)),?_⟩
  rw [shear,map_sub,hy.face_zero (by decide),sub_zero]
  exact ((isWeightedHomogeneous_X K _ 0).C_mul a).weightedHomogeneousComponent_same

theorem Cap.push_total (h : Cap (dir 1 1) P A Q) (a d z c : K) :
    Cap (dir 1 1) (C c*push a d z P) A (C c*push a d z Q) :=
  h.change (shear_total a d z) ⟨(bound_y K _).C_mul _,
    ((isWeightedHomogeneous_X K _ 1).C_mul d).weightedHomogeneousComponent_same⟩ c

theorem Cap.push_axis (h : Cap (axis 0) P A Q) (a d z c : K) :
    Cap (axis 0) (C c*push a d z P) A (C c*subst (C a*x K) (C d*y K) Q) :=
  h.change (shear_axis a d z) ⟨(bound_y K _).C_mul _,
    ((isWeightedHomogeneous_X K _ 1).C_mul d).weightedHomogeneousComponent_same⟩ c

theorem push_y (a d z : K) : push a d z (y K) = C d*y K := subst_y _ _
theorem push_C (a d z c : K) : push a d z (C c) = C c := subst_C _ _ _

theorem Scale.first (p : Scale z v d e κ l t a c q w b) : push a d z (pencil z) = C (z*a)*x K := by
  rw [Atlas.pencil,push,map_add,map_mul,subst_C,subst_x,subst_y,Atlas.shear,mul_sub,← mul_assoc,
    ← mul_assoc,← map_mul,← map_mul,p.erase]
  ring

theorem Scale.second (p : Scale z v d e κ l t a c q w b) :
    push a d z (pencil (z-v)) = C ((z-v)*a)*(x K+C q*y K) := by
  rw [Atlas.pencil,push,map_add,map_mul,subst_C,subst_x,subst_y,Atlas.shear,map_mul]
  have ht := congrArg (C : K →+* Plane K) p.shear
  simp only [map_sub,map_mul] at ht
  simp only [map_sub]
  linear_combination y K*ht

theorem Scale.line_at (p : Scale z v d e κ l t a c q w b) (ρ : K) :
    C d*push a d z (slopeLine z v κ ρ) = x K+C q*y K+C (d*ρ) := by
  change C d*push a d z (C (-κ⁻¹)*Atlas.pencil (z-v)+C ρ) = _
  rw [map_add,map_mul,push_C,push_C,p.second,mul_add,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul,p.line,map_one,one_mul,map_mul]

end J2.ThreeEightyFour.Atlas
