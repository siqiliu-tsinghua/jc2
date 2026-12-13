module

public import J2.TwoHundred.Seven.Variation

/-! # Removing the known second-order contribution at the (7,9) corner -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {f g p q t u : Polynomial K} {d c b κ r l : K}

def quadratic (a b : ℕ) (f : Polynomial K) :=
  3*X^2*derivative (derivative f)-(a:Polynomial K)*X*derivative f+(b:Polynomial K)*f

theorem quadratic_coeff (a b i : ℕ) (f : Polynomial K) :
    (quadratic a b f).coeff i = (3*i*(i-1)-(a:K)*i+b)*f.coeff i := by
  have he : quadratic a b f =
      3*GD.radial (GD.radial f)-((a:Polynomial K)+3)*GD.radial f+(b:Polynomial K)*f := by
    rw [quadratic,GD.radial,GD.radial,derivative_mul,derivative_X]; ring
  rw [he,add_mul (a:Polynomial K),coeff_add,coeff_sub,coeff_add,
    ← map_ofNat (C : K →+* Polynomial K) 3,coeff_C_mul,coeff_C_mul,
    coeff_natCast_mul,coeff_natCast_mul,GD.radial_coeff,GD.radial_coeff]
  ring

theorem remainder (he : linear 2 f g t u+interaction p q = 3*C κ*X^15)
    (hc : 3*f*derivative g-4*derivative f*g = C κ*X^15) (h : First f g p q r l) :
    linear 2 f g (6*t-C r^2*quadratic 38 140 f)
        (6*u-C r^2*quadratic 52 252 g-2*C l*X^2*p) = 18*C κ*X^15 := by
  have h₁ := congrArg derivative hc
  have h₂ := congrArg derivative h₁
  have hq := h.right
  have hd := congrArg derivative hq
  rw [h.left] at he ⊢
  unfold linear interaction at he
  unfold linear quadratic
  simp only [derivative_mul,derivative_pow,derivative_add,derivative_sub,derivative_C,
    derivative_X,derivative_ofNat,derivative_one,map_zero] at h₁ h₂ hd he ⊢
  norm_num [map_ofNat] at h₁ h₂ hd he ⊢
  linear_combination 6*he - 2*C r*(2*(X*derivative f-7*f) -
      3*X*(X*derivative (derivative f)-6*derivative f))*hq -
    4*C r*X*(X*derivative f-7*f)*hd -
    C r^2*(3*X^3*h₂-86*X^2*h₁+660*X*hc)

theorem quadratic_le {a b n : ℕ} (hd : f.natDegree = n+1)
    (h : 3*(n+1)*n+b = a*(n+1)) : (quadratic a b f).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [quadratic_coeff]
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with he|he
  · subst i
    have hh := congrArg (fun z : ℕ => (z:K)) h
    push_cast at hh ⊢
    linear_combination f.coeff (n+1)*hh
  rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

def corrected (r : K) (f t : Polynomial K) := 6*t-C r^2*quadratic 38 140 f

theorem Model.correction (h : Model f g p q t u d c b κ) (hs : First f g p q r l) :
    ∃ U : Polynomial K, (corrected r f t).natDegree ≤ 6 ∧ U.natDegree ≤ 8 ∧
      linear 2 f g (corrected r f t) U = 18*C κ*X^15 := by
  refine ⟨_,?_,?_,remainder h.second h.corner hs⟩
  · rw [corrected,← map_pow,← map_ofNat (C : K →+* Polynomial K) 6]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.dt)
      ((natDegree_C_mul_le ..).trans (quadratic_le h.df (by decide))))
  · rw [← map_pow,← map_ofNat (C : K →+* Polynomial K) 6,
      ← map_ofNat (C : K →+* Polynomial K) 2,← map_mul,mul_assoc (C (2*l))]
    apply (natDegree_sub_le ..).trans
    refine max_le ((natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans h.du)
      ((natDegree_C_mul_le ..).trans (quadratic_le h.dg (by decide)))))
      ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_))
    rw [natDegree_X_pow]
    exact Nat.add_le_add_left h.dp 2

end J2.TwoHundred.Seven
