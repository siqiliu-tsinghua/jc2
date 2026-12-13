module

public import J2.TwoRoots.Eval

/-! # Clearing a reciprocal coordinate that has a simple pole -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P W V : Plane K} {n i : ℕ}

theorem entry_x_vertical (p : Polynomial K) (n i j : ℕ) :
    entry (x K^n*vertical p) i j = if i = n then p.coeff j else 0 := by
  rw [← slice_coeff,slice_x_pow_mul,slice_vertical,mul_comm,Polynomial.coeff_C_mul_X_pow]

theorem Bound.expand_x (h : Bound (axis 0) P n) :
    P = ∑ i ∈ Finset.range (n+1), x K^i * vertical (coeffX P i) := by
  ext t
  rw [← idx_eta t,coeff_sum]
  change entry P (t 0) (t 1) = ∑ i ∈ Finset.range (n+1),
    entry (x K^i * vertical (coeffX P i)) (t 0) (t 1)
  simp only [entry_x_vertical,Finset.sum_ite_eq,Finset.mem_range,coeffX_coeff]
  split
  · rfl
  · rename_i hi
    rw [← coeffX_coeff,h.coeffX_zero (by omega),Polynomial.coeff_zero]

namespace TwoRoots

def subY (V : Plane K) (p : Polynomial K) := subst 0 V (vertical p)

theorem border_subY (V : Plane K) (p : Polynomial K) :
    border (subY V p) = p.comp (border V) := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    rw [subY,map_add,map_add,map_add,← subY,← subY,ip,iq,Polynomial.add_comp]
  | monomial i c => simp [subY,← Polynomial.C_mul_X_pow_eq_monomial]

theorem eval_subY (V : Plane K) (p : Polynomial K) (t : RatPlane K) :
    embed K (subY V p) = atPair (base K) t (embed K V) (vertical p) := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    rw [subY,map_add,map_add,map_add,← subY,← subY,ip,iq,map_add]
  | monomial i c => simp [subY,base,← Polynomial.C_mul_X_pow_eq_monomial]

def clearX (P W V : Plane K) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), x K^(n-i)*W^i*subY V (coeffX P i)

theorem clearX_at (P W V : Plane K) (h : Bound (axis 0) P n) :
    embed K (clearX P W V n) = (embed K (x K))^n*
      atPair (base K) (embed K W/embed K (x K)) (embed K V) P := by
  conv_rhs => arg 2; arg 2; rw [h.expand_x]
  rw [clearX,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,map_mul,map_pow,map_pow,eval_subY _ _ (embed K W/embed K (x K)),
    map_mul,map_pow,at_x,div_pow]
  have hh := sx_ne K
  have he : embed K (x K)^(n-i)*embed K (x K)^i = embed K (x K)^n := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [← he]
  field_simp

theorem clearX_border (P : Plane K) (n : ℕ) (V : Plane K) (hw : border W = 1) :
    border (clearX P W V n) = (coeffX P n).comp (border V) := by
  rw [clearX,map_sum,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp [hw,border_subY]
  intro i hi hn
  have hh : n-i ≠ 0 := by have := Finset.mem_range.mp hi; omega
  simp [hh]

/-- Evaluating at W/X and V recovers the original polynomial
times (W/X)^e. The initial value of V will be a translate of Y. -/
def Returns (e : ℕ) (T P W V : Plane K) : Prop :=
  atPair (base K) (embed K W/embed K (x K)) (embed K V) T =
    (embed K W/embed K (x K))^e * embed K P

variable {e : ℕ} {T : Plane K} {d : K}

theorem Returns.clear (h : Returns e T P W V) (ht : Bound (axis 0) T n) (hle : e ≤ n) :
    clearX T W V n = x K^(n-e)*W^e*P := by
  apply inj K
  rw [clearX_at _ _ _ ht,h,map_mul,map_mul,map_pow,map_pow,div_pow]
  have hh := sx_ne K
  have he : embed K (x K)^(n-e)*embed K (x K)^e = embed K (x K)^n := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  rw [← he]
  field_simp

theorem Returns.bound (h : Returns e T P W V) (hw : border W = 1)
    (hv : border V = Polynomial.X+Polynomial.C d) : Bound (axis 0) T e := by
  by_cases hn : T = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨a,ht⟩ := top_exists (axis 0) hn
  obtain ⟨m,hm,he⟩ := ht.realized
  rw [wt_axis] at he
  subst a
  apply ht.bound.mono
  by_contra! hh
  have hz := congrArg border (h.clear ht.bound (by omega))
  rw [clearX_border _ _ _ hw,hv,map_mul,map_mul,map_pow,border_x,
    zero_pow (by omega : m 0-e ≠ 0),zero_mul,zero_mul,Polynomial.comp_X_add_C_eq_zero_iff] at hz
  have h₁ := coeffX_coeff T (m 0) (m 1)
  rw [hz,Polynomial.coeff_zero,entry,idx_eta] at h₁
  exact mem_support_iff.mp hm h₁.symm

end TwoRoots
end J2
