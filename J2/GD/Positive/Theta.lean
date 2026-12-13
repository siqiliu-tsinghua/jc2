module

public import J2.Univariate.Euler

/-! # The homogeneous part of the positive clock -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n d e : ℕ} {f g : Polynomial K}

def radial (f : Polynomial K) : Polynomial K := X*derivative f

theorem radial_coeff (f : Polynomial K) (i : ℕ) :
    (radial f).coeff i = i*f.coeff i := by
  cases i with
  | zero => simp [radial]
  | succ i =>
    rw [radial,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem radial_le (f : Polynomial K) : (radial f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [radial_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

def theta (m n : ℕ) (f g : Polynomial K) : Polynomial K :=
  m*(radial f*g)-n*(f*radial g)

theorem theta_eq (m n : ℕ) (f g : Polynomial K) :
    theta m n f g = X*((m:Polynomial K)*g*derivative f - (n:Polynomial K)*f*derivative g) := by
  unfold theta radial
  ring

theorem theta_coeff (m n : ℕ) (f g : Polynomial K) (i : ℕ) :
    (theta m n f g).coeff i =
      m*(radial f*g).coeff i - n*(f*radial g).coeff i := by
  rw [theta,coeff_sub,coeff_natCast_mul,coeff_natCast_mul]

theorem theta_le (m n : ℕ) (f g : Polynomial K) :
    (theta m n f g).natDegree ≤ f.natDegree + g.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h₁ := Nat.add_le_add_right (radial_le f) g.natDegree
  have h₂ := Nat.add_le_add_left (radial_le g) f.natDegree
  rw [theta_coeff,coeff_eq_zero_of_natDegree_lt
      ((natDegree_mul_le.trans h₁).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans h₂).trans_lt hi)]
  ring

theorem theta_top (m n : ℕ) (f g : Polynomial K) :
    (theta m n f g).coeff (f.natDegree+g.natDegree) =
      ((m:K)*f.natDegree-n*g.natDegree)*f.leadingCoeff*g.leadingCoeff := by
  rw [theta_coeff,coeff_mul_add_eq_of_natDegree_le (radial_le f) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (radial_le g),radial_coeff,radial_coeff,
    coeff_natDegree,coeff_natDegree]
  ring

theorem theta_sub (m n : ℕ) (f g h : Polynomial K) :
    theta m n f (g-h) = theta m n f g - theta m n f h := by
  simp only [theta_eq,map_sub]
  ring

theorem theta_add (m n : ℕ) (f g h : Polynomial K) :
    theta m n f (g+h) = theta m n f g + theta m n f h := by
  simp only [theta_eq,map_add]
  ring

theorem theta_scale (m n : ℕ) (f g : Polynomial K) (a : K) :
    theta m n f (C a*g) = C a * theta m n f g := by
  simp only [theta_eq,derivative_mul,derivative_C]
  ring

theorem degree_drop (h : f.natDegree ≤ d) (hz : f.coeff d = 0) (hd : 0 < d) :
    f.natDegree < d := by
  by_contra! hle
  rw [← le_antisymm h hle,coeff_natDegree,leadingCoeff_eq_zero] at hz
  rw [hz,natDegree_zero] at hle
  omega

theorem theta_drop (he : m*f.natDegree = n*g.natDegree) (hf : 0 < f.natDegree) :
    (theta m n f g).natDegree < f.natDegree+g.natDegree := by
  apply degree_drop (theta_le _ _ _ _) _ (by omega)
  rw [theta_top,← Nat.cast_mul,← Nat.cast_mul,he,sub_self,zero_mul,zero_mul]

variable [CharZero K]

theorem theta_degree (hf : f ≠ 0) (hg : g ≠ 0) (he : m*f.natDegree ≠ n*g.natDegree) :
    theta m n f g ≠ 0 ∧ (theta m n f g).natDegree = f.natDegree+g.natDegree := by
  have ht : (theta m n f g).coeff (f.natDegree+g.natDegree) ≠ 0 := by
    rw [theta_top,← Nat.cast_mul,← Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
      (leadingCoeff_ne_zero.mpr hf)) (leadingCoeff_ne_zero.mpr hg)
  exact ⟨fun h => ht (by rw [h,coeff_zero]),
    le_antisymm (theta_le _ _ _ _) (le_natDegree_of_ne_zero ht)⟩

end J2.GD
