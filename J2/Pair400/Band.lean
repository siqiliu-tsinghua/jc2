module

public import J2.Pair400.Jacobian
public import J2.Coefficients.Shift

/-! # 按权二比一重排双端表 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : Polynomial K} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

structure Band (r : ℕ) (P : Plane K) : Prop where
  cap : Bound (dir 1 1) P (↑(10*r:ℕ))
  lo : Bound (inward 1 2) P (-((9:ℤ)*r))
  hi : Bound (dir 2 1) P (↑(11*r:ℕ))

theorem Bridge.band [CharZero K] (h : Bridge P R r d p) (hd : d ≠ 0) :
    Band r (faceSide d r R) :=
  ⟨swing_cap h.cap _,swing_low h.here.low _ _,h.upper hd⟩

def bend (r : ℕ) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun i : Exponent => monomial (idx (i 0) (2*i 0+i 1-9*r)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem bend_mono (r : ℕ) (i : Exponent) (a : K) :
    bend r (monomial i a) = monomial (idx (i 0) (2*i 0+i 1-9*r)) a := by
  unfold bend
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single i a) = _
  rw [Finsupp.lsum_single]

theorem bend_hit {e : Exponent} (h : e ∈ (bend r P).support) :
    ∃ i ∈ P.support, e = idx (i 0) (2*i 0+i 1-9*r) := by
  by_contra! he
  apply mem_support_iff.mp h
  rw [P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [bend_mono,coeff_monomial,ite_eq_right (Ne.symm (he _ hi))]

theorem Band.terms {e : Exponent} (h : Band r P) (he : e ∈ P.support) :
    e 0+e 1 ≤ 10*r ∧ 9*r ≤ 2*e 0+e 1 ∧ 2*e 0+e 1 ≤ 11*r := by
  have hu := h.cap _ he
  have hv := h.lo _ he
  have hw := h.hi _ he
  rw [wt_dir] at hu hw
  rw [wt_inward] at hv
  omega

theorem Band.high (h : Band r P) : Bound (axis 1) (bend r P) (↑(2*r:ℕ)) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := bend_hit he
  have := h.terms hi
  rw [wt_axis,idx_right]
  omega

theorem bend_degree (P : Plane K) (r j : ℕ) :
    (slice (bend r P) j).natDegree ≤ (9*r+j)/2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [slice_coeff]
  by_contra he
  obtain ⟨i,hi,he'⟩ := bend_hit (mem_support_iff.mpr he)
  rw [idx_eq_iff] at he'
  omega

def warp := subst (x K*y K^2) (y K)

theorem Band.warp_eq (h : Band r P) : Pair400.warp P = y K^(9*r)*bend r P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hx := (h.terms hi).2.1
  rw [bend_mono,monomial_pair,monomial_pair,idx_left,idx_right,Pair400.warp,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul,
    show y K^(9*r)*(MvPolynomial.C (P.coeff i)*(x K^i 0*y K^(2*i 0+i 1-9*r))) =
      MvPolynomial.C (P.coeff i)*(x K^i 0*(y K^(2*i 0+i 1-9*r)*y K^(9*r))) by ring,
    ← pow_add,Nat.sub_add_cancel hx,pow_add]
  ring

theorem warp_inj : Function.Injective (warp (K := K)) := by
  intro P Q he
  apply slice_ext
  intro j
  ext i
  have aux (P : Plane K) :
      entry (warp P) i (2*i+j) = entry P i j := by
    conv_lhs => rw [P.as_sum,map_sum,entry,coeff_sum]
    conv_rhs => rw [P.as_sum,entry,coeff_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hv : warp (monomial e (P.coeff e)) =
        monomial (idx (e 0) (2*e 0+e 1)) (P.coeff e) := by
      rw [monomial_pair,monomial_pair,idx_left,idx_right,warp,map_mul,map_mul,map_pow,
        map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul,pow_add]
      ring
    simp only [hv,coeff_monomial,idx_eq_iff,
      show (e 0 = i ∧ 2*e 0+e 1 = 2*i+j) ↔ e = idx i j by
        constructor
        · intro h
          exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
        · rintro rfl; simp]
  rw [slice_coeff,slice_coeff,← aux P,← aux Q,he]

end J2.Pair400
