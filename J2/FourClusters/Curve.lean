module

public import J2.FourClusters.View

/-! # Evaluation along a curve and composition of the two changes of scale -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


/-- Polynomial evaluation along the chosen centre in the original chart. -/
def atCurve (f : K[X]) : Plane K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then X else f

@[simp] theorem atCurve_x (f : K[X]) : atCurve f (x K) = X := by simp [atCurve,x]
@[simp] theorem atCurve_y (f : K[X]) : atCurve f (y K) = f := by simp [atCurve,y]
@[simp] theorem atCurve_C (f : K[X]) (a : K) : atCurve f (MvPolynomial.C a) = C a :=
  MvPolynomial.aeval_C _ _

@[simp] theorem atCurve_along (f g : K[X]) : atCurve f (along g) = g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial i c => rw [← C_mul_X_pow_eq_monomial]; simp

theorem atCurve_border (f : K[X]) (P : Plane K) :
    (atCurve f P).eval 0 = (border P).eval (f.eval 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change (atCurve f (p*x K)).eval 0 = (border (p*x K)).eval _
      simp
    change (atCurve f (p*y K)).eval 0 = (border (p*y K)).eval _
    simp [ih]

/-- The two successive substitutions have ramification four and total
transverse order nineteen. -/
def scope (f : K[X]) : Plane K →ₐ[K] Plane K :=
  subst (x K^4) (along (expand K 4 f)+x K^19*y K)

theorem expanded (P : Plane K) (f : K[X]) :
    subst (x K^4) P (along f) = along (expand K 4 f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial i c => rw [← C_mul_X_pow_eq_monomial]; simp

def curve (z : K) (f : K[X]) := C z+X*f

@[simp] theorem curve_zero (z : K) (f : K[X]) : (curve z f).eval 0 = z := by
  simp [curve]

theorem telescope (P : Plane K) (f : K[X]) (z : K) :
    zoom 15 4 (translateY f (zoom 1 1 (center z P))) = scope (curve z f) P := by
  simp only [zoom,translateY,center,subst_subst,subst_x,subst_y,map_pow,map_mul,map_add,
    subst_C,expanded,scope,curve,expand_C,expand_X,along_C,along_X,pow_one]
  rw [show x K^4*(x K^15*y K+along (expand K 4 f))+MvPolynomial.C z =
      MvPolynomial.C z+x K^4*along (expand K 4 f)+x K^19*y K by ring]

theorem scope_linear (P : Plane K) (f : K[X]) :
    ∃ g : K[X], x K^25 ∣ scope f P -
      (along (expand K 4 (atCurve f P))+x K^19*along (expand K 4 g)*y K) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp [scope]⟩
  | add p q hp hq =>
    obtain ⟨g,U,hu⟩ := hp
    obtain ⟨h,V,hv⟩ := hq
    refine ⟨g+h,U+V,?_⟩
    simp only [map_add]
    linear_combination hu+hv
  | mul_X p i ih =>
    obtain ⟨g,U,hu⟩ := ih
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change ∃ _, _ ∣ scope f (p*x K) - _
      refine ⟨g*X,U*x K^4,?_⟩
      simp only [map_mul,map_pow,atCurve_x,expand_X,along_X,show scope f (x K) = x K^4 from subst_x ..]
      linear_combination x K^4*hu
    change ∃ _, _ ∣ scope f (p*y K) - _
    refine ⟨g*f+atCurve f p,U*scope f (y K)+x K^13*along (expand K 4 g)*y K^2,?_⟩
    simp only [map_mul,atCurve_y,map_add,scope,subst_y] at *
    linear_combination (along (expand K 4 f)+x K^19*y K)*hu

end J2.FourClusters
