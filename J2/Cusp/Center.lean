module

public import J2.Cusp.Jet
public import J2.GD.Flux.Transport

/-! # Coordinates at a root of the vertical derivative -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}

def origin (P : Plane K) (z : K) := center z P - MvPolynomial.C ((border P).eval z)

def Regular (P : Plane K) (z : K) : Prop :=
  (coeffX P 1).eval z ≠ 0 ∨
    (derivative (coeffX P 1)).eval z ^ 2 ≠
      (derivative (Point.base P)).eval z * (coeffX (MvPolynomial.pderiv 0 P) 1).eval z

theorem origin_zero (P : Plane K) (z : K) : entry (origin P z) 0 0 = 0 := by
  rw [entry,← border_coeff,coeff_zero_eq_eval_zero,origin,map_sub,border_center,border_C,
    eval_sub,eval_comp,eval_add,eval_X,eval_C,zero_add,eval_C,sub_self]

theorem origin_base (P : Plane K) (z : K) :
    Point.base (origin P z) = (Point.base P).comp (X+C z) := by
  simp [Point.base,origin,border_center,derivative_comp]

theorem origin_jac (he : jac P Q = MvPolynomial.C J*x K^d) (z : K) :
    jac (origin P z) (origin Q z) = MvPolynomial.C J*x K^d := by
  have hv : jac (origin P z) (origin Q z) = jac (center z P) (center z Q) := by
    simp [jac,origin]
  rw [hv,center,jac_subst,jac_x,he,map_mul,map_pow,subst_C,subst_x]
  simp [y]

theorem origin_coefficient (P : Plane K) (z : K) (h : i ≠ 0) :
    entry (origin P z) i j = ((coeffX P i).comp (X+C z)).coeff j := by
  rw [origin,entry_sub,← coeffX_coeff,coeffX_center,← coeffX_coeff,← vertical_C,coeffX_vertical,
    ite_eq_right h,coeff_zero,sub_zero]

theorem comp_coeff (f : K[X]) (z : K) :
    (f.comp (X+C z)).coeff 1 = (derivative f).eval z := by
  have hh := coeff_derivative (f.comp (X+C z)) 0
  simpa [derivative_comp,coeff_zero_eq_eval_zero] using hh.symm

theorem regular_jet (h : Regular P z) : GoodJet (origin P z) := by
  rcases h with h|h
  · left
    simpa [origin_coefficient _ _ one_ne_zero,coeff_zero_eq_eval_zero] using h
  right
  have ht := comp_coeff (Point.base P) z
  rw [← origin_base,Point.base,coeff_derivative,border_coeff,← entry] at ht
  have hu : (coeffX (MvPolynomial.pderiv 0 P) 1).eval z = entry (origin P z) 2 0 * 2 := by
    have he := congrArg (fun f => f.eval z) (show coeffX (MvPolynomial.pderiv 0 P) 1 =
        coeffX P 2 * C 2 by
      ext i
      norm_num [coeff_mul_C,coeffX_coeff,entry_dx])
    simpa [origin_coefficient _ _ (by decide : (2:ℕ) ≠ 0),coeff_zero_eq_eval_zero] using he
  rw [origin_coefficient _ _ one_ne_zero,comp_coeff]
  apply ne_of_ne_of_eq h
  rw [← ht,hu]
  push_cast
  ring

variable [CharZero K]

theorem origin_starts (hf : Point.base P ≠ 0) (ho : (Point.base P).rootMultiplicity z = k) :
    Starts (origin P z) (k+1) := by
  rw [rootMultiplicity_eq_natTrailingDegree,← origin_base] at ho
  have hn : Point.base (origin P z) ≠ 0 := by
    rw [origin_base]
    exact mt comp_X_add_C_eq_zero_iff.mp hf
  have hm := coeff_natTrailingDegree_ne_zero.mpr hn
  rw [ho,Point.base,coeff_derivative] at hm
  have hh := left_ne_zero_of_mul hm
  refine ⟨fun h => hh (by rw [h,coeff_zero]),le_antisymm
    (natTrailingDegree_le_of_ne_zero hh) ?_⟩
  apply le_of_not_gt
  intro hlt
  have ht := coeff_natTrailingDegree_ne_zero.mpr (show border (origin P z) ≠ 0 from
    fun h => hh (by rw [h,coeff_zero]))
  cases he : (border (origin P z)).natTrailingDegree with
  | zero => rw [he,border_coeff,← entry,origin_zero] at ht; contradiction
  | succ i =>
    have he' := coeff_eq_zero_of_lt_natTrailingDegree
      (show i < (Point.base (origin P z)).natTrailingDegree by omega)
    rw [Point.base,coeff_derivative] at he'
    rw [he] at ht
    exact mul_ne_zero ht (by exact_mod_cast Nat.succ_ne_zero i) he'

omit [CharZero K] in
theorem local_divisor (h : ∀ i < k, (f.comp (X+C z)).coeff i = 0) :
    (X-C z)^k ∣ f := by
  obtain ⟨u,hu⟩ := X_pow_dvd_iff.mpr h
  have he := congrArg (fun T => T.comp (X-C z)) hu
  rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at he
  exact ⟨_,he⟩

theorem contact [IsAlgClosed K] (hd : 4 ≤ d) (h : Regular P z)
    (hp : Point.base P ≠ 0) (ho : (Point.base P).rootMultiplicity z = k) (hk : 0 < k)
    (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^d) :
    ∃ c : K, (X-C z)^(2*k+1) ∣ Point.base Q-C c*Point.base P := by
  obtain ⟨c,hc⟩ := flat hd (origin_starts hp ho) (by omega) (regular_jet h) (origin_zero Q z)
    hj (origin_jac he z)
  refine ⟨c,local_divisor ?_⟩
  intro i hi
  rw [sub_comp,mul_comp,C_comp,← origin_base,← origin_base,Point.base,Point.base,
    coeff_sub,coeff_C_mul,coeff_derivative,coeff_derivative,border_coeff,border_coeff,
    ← entry,← entry,hc (i+1) (by omega)]
  ring

end J2.Cusp
