module

public import J2.AxisEight.Taylor

/-! # Common numerators and their degrees through order seven -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

variable [CharZero K]

/-- Differentiation with respect to the first output before the common
denominator is introduced. The coefficient of order i+1 uses d^(2i+1). -/
def raw (d q : K[X]) : ℕ → K[X]
  | 0 => derivative q
  | n+1 => C (n+2:K)⁻¹*(d*derivative (raw d q n)-(2*(n:K[X])+1)*derivative d*raw d q n)

def numerator (d q : K[X]) : ℕ → K[X]
  | 0 => d^13*q
  | n+1 => d^(12-2*n)*raw d q n

theorem diff_shift (d r : K[X]) (m n : ℕ) (hm : m+2*n = 10) :
    diff d (d^(m+2)*r) =
      (n+2:K[X])*d^2*(d^m*(C (n+2:K)⁻¹*(d*derivative r-(2*(n:K[X])+1)*derivative d*r))) := by
  have h₀ : (n+2:K) ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
  have h₁ : (n+2:K[X])*C (n+2:K)⁻¹ = 1 := by
    simpa only [map_mul,map_add,map_natCast,map_ofNat,map_one] using congrArg C (mul_inv_cancel₀ h₀)
  have hc : (m:K[X])+2*n = 10 := by exact_mod_cast hm
  rw [diff,derivative_mul,derivative_pow,show m+2-1 = m+1 by omega,pow_add d m 2,
    pow_succ d m,Nat.cast_add,Nat.cast_ofNat,map_add,map_natCast,map_ofNat]
  linear_combination
    d^m*d^2*derivative d*r*hc -
      d^m*d^2*(d*derivative r-(2*(n:K[X])+1)*derivative d*r)*h₁

theorem numerator_step (d q : K[X]) (i : ℕ) (hi : i < 7) :
    diff d (numerator d q i) = (i+1:K[X])*d^2*numerator d q (i+1) := by
  cases i with
  | zero =>
    norm_num [diff,numerator,raw,derivative_mul,derivative_pow,map_ofNat]
    ring
  | succ i =>
    rw [numerator,numerator,raw,show 12-2*i = 12-2*(i+1)+2 by omega,
      diff_shift d _ _ i (by omega),Nat.cast_succ]
    ring

theorem next_degree (hd : d.natDegree = 26) (hr : 27*i+r.natDegree = 374)
    (he : diff d r = (i+1:K[X])*d^2*s) :
    27*(i+1)+s.natDegree = 374 := by
  have hh : (diff d r).natDegree = 25+r.natDegree := by
    apply le_antisymm
    · unfold diff
      refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_)
        (natDegree_mul_le.trans ?_))
      · rw [natDegree_derivative]; omega
      have ht := natDegree_mul_le (p := 13) (q := derivative d)
      rw [natDegree_derivative,natDegree_ofNat] at ht
      omega
    by_contra! hn
    have ht := Quartic.leading (A := d) (N := r) (F := -diff d r) 13 1
      (by omega) (by omega) (by norm_num [diff];ring) (by rw [natDegree_neg];omega)
    omega
  have hs : s ≠ 0 := by
    intro hh'
    rw [he,hh',mul_zero,natDegree_zero] at hh
    omega
  have h₀ : (i+1:K[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hn := ne_zero_of_natDegree_gt (show 0 < d.natDegree by omega)
  rw [he,natDegree_mul (mul_ne_zero h₀ (pow_ne_zero 2 hn)) hs,
    natDegree_mul h₀ (pow_ne_zero 2 hn),natDegree_pow,hd,
    show (i:K[X])+1 = C (i+1:K) by rw [map_add,map_natCast,map_one],natDegree_C] at hh
  omega

theorem numerator_degree (hd : d.natDegree = 26) (hq : q.natDegree = 36)
    (hi : i ≤ 7) : 27*i+(numerator d q i).natDegree = 374 := by
  induction i with
  | zero =>
    rw [numerator,natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt
      (show 0 < d.natDegree by omega))) (ne_zero_of_natDegree_gt (show 0 < q.natDegree by omega)),
      natDegree_pow,hd,hq]
  | succ i ih => exact next_degree hd (ih (by omega)) (numerator_step d q i (by omega))

theorem numerator_ne (hd : d.natDegree = 26) (hq : q.natDegree = 36)
    (hi : i ≤ 7) : numerator d q i ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < (numerator d q i).natDegree by
    have := numerator_degree hd hq hi
    omega)

end J2.AxisEight
