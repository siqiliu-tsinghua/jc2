module

public import J2.TriplePair392.Raw
public import J2.Quintic.Shift

/-! # Clearing the quadratic denominator -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

def coord (A : Polynomial K) := vertical (quad K)*x K + vertical A

def raise (n : ℕ) (A : Polynomial K) (P : Plane K) :=
  ∑ i ∈ Finset.range (n+1), (x K-vertical A)^i * vertical (quad K^(n-i)*coeffX P i)

theorem quad_ne (K : Type*) [Field K] : vertical (quad K) ≠ 0 := by
  intro he
  exact quad_monic.ne_zero (show quad K = 0 by rw [← border_vertical (quad K),he,map_zero])

theorem raise_top (n : ℕ) (A : Polynomial K) (P : Plane K) :
    coeffX (raise n A P) n = coeffX P n := by
  rw [raise,coeffX_sum,Finset.sum_eq_single_of_mem n (by simp),
    coeffX_mul_vertical,coeffX_shift_top A le_rfl,ite_eq_left rfl,Nat.sub_self,
    pow_zero,one_mul,one_mul]
  intro i hi hn
  rw [coeffX_mul_vertical,coeffX_shift_top A (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    ite_eq_right hn.symm,zero_mul]

theorem raise_subst (A : Polynomial K) (h : Bound (axis 0) P n) :
    subst (coord A) (y K) (raise n A P) = vertical (quad K)^n*P := by
  conv_rhs => rw [h.expand_x]
  rw [raise,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [map_mul,map_pow,map_sub,subst_x,subst_vertical,subst_vertical,coord,
    add_sub_cancel_right,map_mul,map_pow,mul_pow]
  have he : i+(n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  conv_rhs => rw [← he,pow_add]
  ring

theorem raise_zero (A : Polynomial K) (P : Plane K) (hi : n < i) :
    coeffX (raise n A P) i = 0 := by
  rw [raise,coeffX_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  rw [coeffX_mul_vertical,coeffX_shift_top A (by omega),ite_eq_right (by omega),zero_mul]

def low (e i : ℕ) := (5*e+2*i+2)/3

theorem Raw.dvd_raise (h : Raw P e) (A : Polynomial K) (i : ℕ) :
    quad K^(low e i) ∣ coeffX (raise (e*2) A P) i := by
  rw [raise,coeffX_sum]
  apply Finset.dvd_sum
  intro j hj
  rw [coeffX_mul_vertical]
  by_cases hi : j < i
  · rw [coeffX_shift_top A hi.le,ite_eq_right hi.ne',zero_mul]
    exact dvd_zero _
  apply dvd_mul_of_dvd_right
  obtain ⟨g,hg⟩ := h.dvd j
  rw [hg,← mul_assoc,← pow_add]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  unfold low req
  omega

open TwoRoots in
theorem coord_inj (A : Polynomial K) :
    Function.Injective (subst (coord A) (y K)) := by
  let u := (embed K (x K) - embed K (vertical A))/embed K (vertical (quad K))
  let ψ := atPair (base K) u (embed K (y K))
  have hy : embed K (vertical (quad K)) ≠ 0 := (map_ne_zero_iff _ (inj K)).mpr (quad_ne K)
  have ha : ψ (vertical A) = embed K (vertical A) := by
    simpa only [subY,subst_vertical,ψ] using (eval_subY (y K) A u).symm
  have hq : ψ (vertical (quad K)) = embed K (vertical (quad K)) := by
    simpa only [subY,subst_vertical,ψ] using (eval_subY (y K) (quad K) u).symm
  have hx : ψ (coord A) = embed K (x K) := by
    rw [coord,map_add,map_mul,hq,ha]
    rw [show ψ (x K) = u from at_x _ _ _]
    unfold u
    rw [mul_div_cancel₀ _ hy,sub_add_cancel]
  have he (T : Plane K) : ψ (subst (coord A) (y K) T) = embed K T := by
    rw [map_subst,show ψ.comp C = base K from RingHom.ext (at_C _ _ _),
      hx,show ψ (y K) = embed K (y K) from at_y _ _ _,base,at_self]
  intro P Q hh
  exact inj K (by rw [← he,hh,he])


end J2.TriplePair392
