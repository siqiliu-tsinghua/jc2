module

public import J2.TwoHundred.Seven.Quotient

/-! # Both ends of a product by a power of the diagonal cubic -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {g p : Polynomial K} {n e : ℕ}

theorem low_zero (f p : Polynomial K) :
    (f*p).coeff 0 = f.coeff 0*p.coeff 0 := by simp [coeff_zero_eq_eval_zero]

theorem low_pow (f : Polynomial K) (n : ℕ) :
    (f^n).coeff 0 = f.coeff 0^n := by simp [coeff_zero_eq_eval_zero]

theorem low_one (f p : Polynomial K) :
    (f*p).coeff 1 = f.coeff 0*p.coeff 1+f.coeff 1*p.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*p.coeff j)]
  simp [Finset.sum_range_succ]

theorem low_two (f p : Polynomial K) :
    (f*p).coeff 2 =
      f.coeff 0*p.coeff 2+f.coeff 1*p.coeff 1+f.coeff 2*p.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*p.coeff j)]
  norm_num [Finset.sum_range_succ]

theorem low_next (f : Polynomial K) (n : ℕ) :
    (f^(n+1)).coeff 1 = (n+1:K)*f.coeff 0^n*f.coeff 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,low_one,low_pow,ih,Nat.cast_succ,pow_succ]
    ring

theorem reflect_power (hd : g.natDegree = 3) (n : ℕ) :
    reflect (n*3) (g^n) = reflect 3 g^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ,reflect_mul _ _ (by rw [natDegree_pow,hd]) hd.le,ih]

section
variable [CharZero K]

theorem low_product (g p : Polynomial K) (h : g.coeff 0 = 1) (n : ℕ) :
    (g^n*p).coeff 0 = p.coeff 0 ∧
    (g^n*p).coeff 1 = n*g.coeff 1*p.coeff 0+p.coeff 1 ∧
    (g^n*p).coeff 2 =
      (n*g.coeff 2+(n:K)*(n-1)/2*g.coeff 1^2)*p.coeff 0+
        n*g.coeff 1*p.coeff 1+p.coeff 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨a,b,c⟩
    rw [pow_succ',mul_assoc,low_two,low_one,low_zero,h,a,b,c,Nat.cast_succ]
    exact ⟨one_mul _,by ring,by ring⟩

theorem top_product (hm : g.Monic) (hd : g.natDegree = 3)
    (hp : p.natDegree ≤ e) (he : 2 ≤ e) (n : ℕ) :
    (g^n*p).coeff (n*3+e) = p.coeff e ∧
    (g^n*p).coeff (n*3+e-1) = n*g.coeff 2*p.coeff e+p.coeff (e-1) ∧
    (g^n*p).coeff (n*3+e-2) =
      (n*g.coeff 1+(n:K)*(n-1)/2*g.coeff 2^2)*p.coeff e+
        n*g.coeff 2*p.coeff (e-1)+p.coeff (e-2) := by
  have h : (reflect 3 g).coeff 0 = 1 := by
    rw [coeff_reflect,revAt_le (by decide),Nat.sub_zero,← hd,hm.coeff_natDegree]
  have hh := low_product _ (reflect e p) h n
  rw [← reflect_power hd,← reflect_mul _ _ (by rw [natDegree_pow,hd]) hp] at hh
  simp only [coeff_reflect,revAt_le (by omega : 0 ≤ n*3+e),revAt_le (by omega : 1 ≤ n*3+e),
    revAt_le (by omega : 2 ≤ n*3+e),revAt_le (Nat.zero_le e),revAt_le (by omega : 1 ≤ e),
    revAt_le he,revAt_le (by decide : 1 ≤ 3),revAt_le (by decide : 2 ≤ 3),Nat.sub_zero] at hh
  exact hh

end

abbrev strip (e : ℕ) (T : Plane K) (i : ℕ) :=
  coeffX (Exchange.angle (↑(7*e:ℕ)) (move T)) i

variable {P T : Plane K} {a : K} {i : ℕ} [CharZero K]

namespace ExchangeData
variable (h : ExchangeData e P T a g)
include h

theorem cap (i : ℕ) : (strip e T i).natDegree ≤ (7*e-i)/3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  have := Exchange.angle_hit h.heavy_bound hn
  omega

theorem top_three (he : 2 ≤ e) (hi : i ≤ 2*e) (hp : p.natDegree ≤ e)
    (hf : coeffX (move T) i = g^(2*e-i)*p) :
    (strip e T 0).coeff i = p.coeff e ∧
    (strip e T 1).coeff i = (↑(2*e-i:ℕ):K)*g.coeff 2*p.coeff e+p.coeff (e-1) ∧
    (strip e T 2).coeff i =
      (↑(2*e-i:ℕ)*g.coeff 1+(↑(2*e-i:ℕ):K)*(↑(2*e-i:ℕ)-1)/2*g.coeff 2^2)*p.coeff e+
        ↑(2*e-i:ℕ)*g.coeff 2*p.coeff (e-1)+p.coeff (e-2) := by
  unfold strip
  rw [h.first_coeff 0 i (by omega),h.first_coeff 1 i (by omega),
    h.first_coeff 2 i (by omega),hf,show 7*e-0-3*i = (2*e-i)*3+e by omega,
    show 7*e-1-3*i = (2*e-i)*3+e-1 by omega,show 7*e-2-3*i = (2*e-i)*3+e-2 by omega]
  exact top_product h.gm h.gd hp he _

theorem constants (he : 2 ≤ e) :
    (strip e T 0).coeff 0 ≠ 0 ∧
    border T = C ((strip e T 0).coeff 0)*g^(2*e)*X^e ∧
    (strip e T 1).coeff 0 = 2*e*g.coeff 2*(strip e T 0).coeff 0 ∧
    (strip e T 2).coeff 0 = (2*e*g.coeff 1+e*(2*e-1)*g.coeff 2^2)*(strip e T 0).coeff 0 := by
  obtain ⟨u,hu,ht⟩ := h.initial
  have hh := h.top_three he (Nat.zero_le _) (p := C u*X^e)
    (by rw [natDegree_C_mul hu,natDegree_X_pow]) (by
      rw [coeffX_zero,move_border,ht,Nat.sub_zero]; ring)
  simp only [coeff_C_mul,coeff_X_pow,ite_true,ite_eq_right (show e-1 ≠ e by omega),
    ite_eq_right (show e-2 ≠ e by omega),Nat.sub_zero,mul_one,mul_zero,add_zero] at hh
  rcases hh with ⟨hh,h₁,h₂⟩
  rw [hh,h₁,h₂]
  push_cast
  exact ⟨hu,ht,rfl,by ring⟩

end ExchangeData

end J2.TwoHundred.Seven
