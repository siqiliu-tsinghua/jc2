module

public import J2.Pair400.Bridge
public import J2.TwoRoots.Differential

/-! # 把两个有限中心分别移到零和无穷远 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

def factor (d : K) := (x K-1)*MvPolynomial.C d⁻¹

def swing (d : K) (n : ℕ) (R : Plane K) :=
  ∑ i ∈ R.support, monomial i (R.coeff i)*(factor d)^(n-(i 0+i 1))

theorem mono_bound (w : Weight) (i : Exponent) (a : K) :
    Bound w (monomial i a) (wt w i) := by
  rw [monomial_pair,wt_pair]
  exact (((bound_x K w).pow _).mul ((bound_y K w).pow _)).C_mul _

theorem swing_cap (h : Bound (dir 1 1) R n) (d : K) :
    Bound (dir 1 1) (swing d n R) n := by
  have hz : Bound (dir 1 1) (factor d) 1 := by
    have he : Bound (dir 1 1) (1 : Plane K) 0 := by simpa using bound_C (dir 1 1) (1:K)
    exact (((bound_x K _).sub (he.mono (by decide))).mul (bound_C _ _)).mono (by decide)
  apply bound_sum
  intro i hi
  have hh := h _ hi
  apply ((mono_bound _ _ _).mul (hz.pow _)).mono
  simp only [wt_dir,mul_one] at hh ⊢
  omega

theorem swing_low (h : Bound (inward 1 2) R A) (d : K) (n : ℕ) :
    Bound (inward 1 2) (swing d n R) A := by
  have hz : Bound (inward 1 2) (factor d) 0 := Residue.nonpos _ 1 2
  apply bound_sum
  intro i hi
  apply ((mono_bound _ _ _).mul (hz.pow _)).mono
  simpa using h i hi

theorem at_swing (h : Bound (dir 1 1) R n) (φ : K →+* L) (u v : L)
    (he : (u-1)*φ d⁻¹ = τ) (ht : τ ≠ 0) :
    atPair φ u v (swing d n R) = τ^n*atPair φ (u/τ) (v/τ) R := by
  have hs := R.as_sum
  conv_rhs => rw [hs,map_sum,Finset.mul_sum]
  rw [swing,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : i 0+i 1 ≤ n := by
    have hh := h i hi
    rw [wt_dir,mul_one,mul_one] at hh
    omega
  simp only [factor,monomial_pair,map_mul,map_pow,map_sub,map_one,at_x,at_y,at_C,he]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hd,pow_add,pow_add]
  rw [div_pow,div_pow]
  field_simp

theorem at_border (P : Plane K) (a : K) :
    (border P).eval a = atPair (RingHom.id K) 0 a P := by
  have hh := at_self ((Polynomial.evalRingHom a).comp (border (K := K)).toRingHom)
  have hc : ((Polynomial.evalRingHom a).comp (border (K := K)).toRingHom).comp MvPolynomial.C = RingHom.id K := by
    apply RingHom.ext; intro b; simp
  rw [hc] at hh
  simpa using (congrArg (fun f : Plane K →+* K => f P) hh.symm)

theorem at_border_swing [CharZero K] (h : Bound (dir 1 1) R n) (hd : d ≠ 0) :
    border (swing d n R) = Polynomial.C ((-d⁻¹)^n) *
      (border R).comp (Polynomial.C (-d)*Polynomial.X) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext
  intro b
  rw [at_border,at_swing h _ _ _ (show (0-1)*(RingHom.id K) d⁻¹ = -d⁻¹ by simp)
    (neg_ne_zero.mpr (inv_ne_zero hd)),zero_div,← at_border,Polynomial.eval_mul,Polynomial.eval_C,
    eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,div_eq_mul_inv,inv_neg,inv_inv,mul_comm b]

theorem Close.swing [CharZero K] (h : Close R r a) (hb : Bound (dir 1 1) R (↑(10*r:ℕ)))
    (hd : d ≠ 0) : Close (Pair400.swing d (10*r) R) r (-a/d) := by
  refine ⟨?_,swing_low h.low _ _⟩
  obtain ⟨c,hc,he⟩ := h.edge
  refine ⟨(-d⁻¹)^(10*r) * c * (-d)^r * (-d)^(9*r),by simp [hd,hc],?_⟩
  have ht : Polynomial.C (-d)*Polynomial.X + Polynomial.C a =
      Polynomial.C (-d)*(Polynomial.X+Polynomial.C (-a/d)) := by
    rw [mul_add,← map_mul,show -d*(-a/d) = a by field_simp]
  rw [at_border_swing hb hd,he,mul_comp,mul_comp,C_comp,pow_comp,add_comp,C_comp,
    X_comp,pow_comp,X_comp,ht,mul_pow,mul_pow (Polynomial.C (-d)) Polynomial.X]
  simp only [map_mul,map_pow]
  ring

end J2.Pair400
