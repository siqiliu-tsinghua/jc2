module

public import J2.Split360.Nine.Scale

/-! # Restrictions on the first two rows of the thirty-fold factor -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def line (b : K) := (X-C b)*(X+C b)
def quad (b : K) := (1:K[X])-C (b^2)*X^2

theorem line_monic (b : K) : (line b).Monic :=
  (monic_X_sub_C b).mul (monic_X_add_C b)

theorem line_degree (b : K) : (line b).natDegree=2 := by
  rw [line,(monic_X_sub_C b).natDegree_mul (monic_X_add_C b),natDegree_X_sub_C,
    natDegree_X_add_C]

theorem power_at (h : Bound (inward 1 3) (center b P) (-(15:ℤ))) (hi : 3*i+j=15) :
    (X-C b)^j ∣ coeffX P i := by
  rw [X_sub_C_pow_dvd_iff,← coeffX_center,X_pow_dvd_iff]
  intro k hk
  rw [coeffX_coeff,entry]
  by_contra hn
  have he := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at he
  omega

theorem angular_entry (h : Bound (inward 1 3) (center b P) (-(15:ℤ))) (hi : 3*i+j=15)
    (hf : coeffX P i=line b^j*f) :
    (initialCol (center b P) 1 3 15).coeff j=(2*b)^j*f.eval b := by
  have hp : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (center b P) (-(↑(1:ℕ)*↑(15:ℕ))) := h
  rw [hp.initial_entry (a:=1) (k:=15) (b:=3) (by decide) (i:=i) (by omega),← coeffX_coeff,coeffX_center,hf,
    line,mul_comp,pow_comp,mul_comp,sub_comp,add_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_pow,mul_assoc,coeff_X_pow_mul',ite_eq_left (by omega),Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_pow,eval_add,eval_add,eval_X,eval_C,zero_add,← two_mul,eval_comp,
    eval_add,eval_X,eval_C,zero_add]

variable [CharZero K]

theorem Angle.divide (h : Angle P b) (hi : 3*i+j=15) (he : 2*j+k=30) :
    ∃ f : K[X], coeffX P i=line b^j*f ∧ f.natDegree ≤ k := by
  have hc : IsCoprime (X-C b) (X+C b) :=
    coprime_linear (by rw [eval_add,eval_X,eval_C,← two_mul]
                       exact mul_ne_zero (by norm_num) h.nz)
  have hx := power_at h.minus hi
  rw [map_neg,sub_neg_eq_add] at hx
  obtain ⟨f,hf⟩ := hc.pow.mul_dvd (power_at h.plus hi) hx
  rw [← mul_pow,← line] at hf
  refine ⟨f,hf,?_⟩
  by_cases hz : f=0
  · simp [hz]
  have hd := h.monic.bound.horizontal_degree i
  rw [hf,natDegree_mul (pow_ne_zero _ (line_monic b).ne_zero) hz,natDegree_pow,line_degree] at hd
  omega

theorem Angle.rows (h : Angle P b) :
    ∃ p q : K[X], coeffX P 1=line b^12*p ∧ p.natDegree ≤ 6 ∧
      coeffX P 2=line b^9*q ∧ q.natDegree ≤ 12 ∧ 3*q.eval b ≠ p.eval b^2 := by
  obtain ⟨p,hp,hd⟩ := h.divide (i:=1) (j:=12) (k:=6) rfl rfl
  obtain ⟨q,hq,hf⟩ := h.divide (i:=2) (j:=9) (k:=12) rfl rfl
  refine ⟨p,q,hp,hd,hq,hf,?_⟩
  intro he
  apply h.test
  have h₀ : coeffX P 0=line b^15*1 := by rw [coeffX_zero,h.front,mul_one];rfl
  rw [angular_entry h.plus rfl hq,angular_entry h.plus rfl h₀,
    angular_entry h.plus rfl hp,eval_one]
  linear_combination (2*b)^24*he

end J2.Split360.Nine
