module

public import J2.Quintic.Equations
public import J2.TwoRoots.Linear
public import J2.Quartic.Plane

/-! # A shift with a polynomial denominator, cleared in each row -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {n i d : ℕ} {A : Polynomial K}

theorem vertical_dx (p : Polynomial K) : pderiv 0 (vertical p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq => rw [map_add,map_add,ip,iq,zero_add]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

theorem subst_vertical (P : Plane K) (p : Polynomial K) :
    subst P (y K) (vertical p) = vertical p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq => rw [map_add,map_add,ip,iq]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

theorem coeffX_vertical (p : Polynomial K) (i : ℕ) :
    coeffX (vertical p) i = if i = 0 then p else 0 := by
  simpa using coeffX_x_vertical p 0 i

theorem coeffX_vertical_mul (p : Polynomial K) (P : Plane K) (i : ℕ) :
    coeffX (vertical p * P) i = p * coeffX P i := by
  rw [coeffX_mul,Finset.sum_eq_single_of_mem 0 (by simp),coeffX_zero,border_vertical,Nat.sub_zero]
  intro j _ hj
  rw [coeffX_vertical,ite_eq_right hj,zero_mul]

theorem coeffX_mul_vertical (P : Plane K) (p : Polynomial K) (i : ℕ) :
    coeffX (P * vertical p) i = coeffX P i*p := by
  rw [mul_comm,coeffX_vertical_mul,mul_comm]

theorem coeffX_sum {ι : Type*} (s : Finset ι) (F : ι → Plane K) (i : ℕ) :
    coeffX (∑ t ∈ s, F t) i = ∑ t ∈ s, coeffX (F t) i := by
  ext j
  rw [coeffX_coeff,Polynomial.finsetSum_coeff]
  simp only [entry,coeff_sum,coeffX_coeff]

theorem coeffX_shift_top (A : Polynomial K) (hi : i ≤ n) :
    coeffX ((x K-vertical A)^i) n = if n = i then 1 else 0 := by
  induction i generalizing n with
  | zero => simpa using coeffX_vertical (1:Polynomial K) n
  | succ i ih =>
    obtain _|n := n
    · omega
    have hp := coeffX_pad ((x K-vertical A)^i) 1 n
    rw [pow_one,add_comm 1] at hp
    rw [pow_succ',sub_mul,coeffX_sub,hp,coeffX_vertical_mul,ih (by omega),ih (by omega),
      ite_eq_right (by omega : n+1 ≠ i),mul_zero,sub_zero]
    simp

namespace Quintic

def coordinate (d : ℕ) (A : Polynomial K) : Plane K := y K^d*x K+vertical A

def lift (d n : ℕ) (A : Polynomial K) (Q : Plane K) :=
  ∑ i ∈ Finset.range (n+1), (x K-vertical A)^i *
    vertical (Polynomial.X^(d*(n-i))*coeffX Q i)

theorem lift_top (d n : ℕ) (A : Polynomial K) (Q : Plane K) :
    coeffX (lift d n A Q) n = coeffX Q n := by
  rw [lift,coeffX_sum,Finset.sum_eq_single_of_mem n (by simp),
    coeffX_mul_vertical,coeffX_shift_top A le_rfl,ite_eq_left rfl,Nat.sub_self,mul_zero,
    pow_zero,one_mul,one_mul]
  intro i hi hn
  rw [coeffX_mul_vertical,coeffX_shift_top A (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    ite_eq_right hn.symm,zero_mul]

theorem lift_subst (d : ℕ) (A : Polynomial K) (h : Bound (axis 0) Q n) :
    subst (coordinate d A) (y K) (lift d n A Q) = y K^(d*n)*Q := by
  conv_rhs => rw [h.expand_x]
  rw [lift,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [map_mul,map_pow,map_sub,subst_x,subst_vertical,subst_vertical,coordinate,
    add_sub_cancel_right,map_mul,map_pow,vertical_X,mul_pow,← pow_mul]
  have he : d*i+d*(n-i) = d*n := by rw [← Nat.mul_add,Nat.add_sub_of_le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [← he,pow_add]
  ring

open TwoRoots in
theorem coordinate_injective (d : ℕ) (A : Polynomial K) :
    Function.Injective (subst (coordinate d A) (y K)) := by
  let u := (embed K (x K) - embed K (vertical A))/embed K (y K)^d
  let ψ := atPair (base K) u (embed K (y K))
  have hy : embed K (y K) ≠ 0 := (map_ne_zero_iff _ (inj K)).mpr (X_ne_zero _)
  have ha : ψ (vertical A) = embed K (vertical A) := by
    simpa only [subY,subst_vertical,ψ] using (eval_subY (y K) A u).symm
  have hx : ψ (coordinate d A) = embed K (x K) := by
    rw [coordinate,map_add,map_mul,map_pow,ha]
    rw [show ψ (y K) = embed K (y K) from at_y _ _ _,show ψ (x K) = u from at_x _ _ _]
    unfold u
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hy),sub_add_cancel]
  have he (T : Plane K) : ψ (subst (coordinate d A) (y K) T) = embed K T := by
    rw [map_subst,show ψ.comp C = base K from RingHom.ext (at_C _ _ _),
      hx,show ψ (y K) = embed K (y K) from at_y _ _ _,base,at_self]
  intro P Q hh
  exact inj K (by rw [← he,hh,he])

end Quintic
end J2
