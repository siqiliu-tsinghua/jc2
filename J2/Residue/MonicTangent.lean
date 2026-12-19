module

public import J2.GD.Positive.Theta

/-! # Infinitesimal change of a monic denominator and its proper numerator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial GD

variable {K : Type*} [Field K] {D E R V : K[X]} {n : ℕ} {a u : K}

/-- The multiplier needed to keep the perturbed denominator monic. -/
def drift (D : K[X]) (n : ℕ) : K[X] := C (↑(n+1:ℕ) : K)*X - C (D.coeff (n+1))

theorem drift_unique (hd : D.natDegree = n+2) (hm : D.coeff (n+2) = 1)
    (he : E.degree < ↑(n+2:ℕ))
    (h : C a*C u*(X*GD.radial D-X*D) = C u*E+D*V) :
    V = C a*C u*drift D n := by
  have hh : D*(V-C a*C u*drift D n) =
      C a*(C u*(X*GD.radial D-X*D-C (↑(n+1:ℕ) : K)*(X*D)+C (D.coeff (n+1))*D))-C u*E := by
    unfold drift
    linear_combination -h
  by_cases hv : V-C a*C u*drift D n = 0
  · exact sub_eq_zero.mp hv
  have hn := ne_zero_of_natDegree_gt (show 0 < D.natDegree by omega)
  have hb : (D*(V-C a*C u*drift D n)).natDegree ≤ n+1 := by
    rw [hh,natDegree_le_iff_coeff_eq_zero]
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      (degree_lt_iff_coeff_zero _ _).mp he _ (by omega),coeff_add,coeff_sub,coeff_sub,
      coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,radial_coeff]
    by_cases h₁ : j = n+1
    · subst j;rw [hm];push_cast;ring
    rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < j+1 by omega)]
    by_cases h₂ : j = n+2
    · subst j; push_cast;ring
    rw [coeff_eq_zero_of_natDegree_lt (show D.natDegree < j by omega)]
    ring
  rw [natDegree_mul hn hv,hd] at hb
  omega

def adjust (D R : K[X]) (n : ℕ) :=
  X*GD.radial R+X*R-drift D n*R-C (R.coeff (n+1))*D

theorem adjust_degree (hd : D.natDegree = n+2) (hm : D.coeff (n+2) = 1)
    (hr : R.degree < ↑(n+2:ℕ)) : (adjust D R n).degree < ↑(n+1:ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [adjust,drift,sub_mul,mul_assoc,coeff_sub,coeff_sub,coeff_add,coeff_sub,coeff_C_mul,
    coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,radial_coeff]
  by_cases h₁ : j = n
  · subst j; push_cast;ring
  rw [(degree_lt_iff_coeff_zero _ _).mp hr _ (by omega : n+2 ≤ j+1)]
  by_cases h₂ : j = n+1
  · subst j;rw [hm];push_cast;ring
  rw [(degree_lt_iff_coeff_zero _ _).mp hr _ (by omega : n+2 ≤ j),
    coeff_eq_zero_of_natDegree_lt (show D.natDegree < j+1 by omega)]
  ring

theorem adjust_dvd {G H L S : K[X]} (hu : u ≠ 0)
    (hE : C a*C u*(X*GD.radial D-X*D) = C u*E+D*(C a*C u*drift D n))
    (hG : C a*(X*GD.radial (R*C u+H*D)+X*(R*C u+H*D))+G =
      R*(C a*C u*drift D n)+S*C u+(H*E+L*D)) :
    D ∣ G-C u*(S-C a*adjust D R n) := by
  have he : C a*(X*GD.radial D-X*D-D*drift D n) = E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hu)
    linear_combination hE
  refine ⟨L-C a*(X*GD.radial H+2*X*H+drift D n*H+C u*C (R.coeff (n+1))),?_⟩
  rw [← he] at hG
  simp only [adjust,GD.radial,map_add,derivative_mul,derivative_C] at hG ⊢
  linear_combination hG

end J2.Residue
