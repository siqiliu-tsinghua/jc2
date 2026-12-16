module

public import J2.AxisEight.Numerator

/-! # The two missing rows and the coefficient of the source -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

variable {ρ : ℕ → K[X]}

theorem pad_coeff (T : Plane K) (r : K[X]) (m i : ℕ) :
    coeffX (x K^m*vertical r*T) i =
      if m ≤ i then r*coeffX T (i-m) else 0 := by
  split
  · rename_i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [mul_assoc,coeffX_pad,coeffX_vertical_mul,Nat.add_sub_cancel_left]
  · rename_i hi
    rw [mul_assoc]
    exact coeffX_vanish (dvd_mul_right ..) (by omega)

theorem delta_pow (hp : Bound (axis 0) P 3) (n i : ℕ) :
    coeffX (delta P^(n+1)) i =
      (if 1 ≤ i then coeffX P 1*coeffX (delta P^n) (i-1) else 0)+
      (if 2 ≤ i then coeffX P 2*coeffX (delta P^n) (i-2) else 0)+
      (if 3 ≤ i then coeffX P 3*coeffX (delta P^n) (i-3) else 0) := by
  have h : delta P = x K^1*vertical (coeffX P 1)+x K^2*vertical (coeffX P 2)+
      x K^3*vertical (coeffX P 3) := by
    have he := hp.expand_x
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,
      coeffX_zero] at he
    unfold delta
    linear_combination he
  rw [pow_succ']
  conv_lhs => lhs; lhs; rw [h]
  rw [add_mul,add_mul,coeffX_add,coeffX_add,pad_coeff,pad_coeff,pad_coeff]

def fifth (b E A : K[X]) (ρ : ℕ → K[X]) :=
  2*E*A*ρ 2 + 3*b*E^2*ρ 3 + 3*b^2*A*ρ 3 + 4*b^3*E*ρ 4 + b^5*ρ 5

def sixth (b E A : K[X]) (ρ : ℕ → K[X]) :=
  A^2*ρ 2 + E^3*ρ 3 + 6*b*E*A*ρ 3 + 4*b^3*A*ρ 4 + 6*b^2*E^2*ρ 4 +
    5*b^4*E*ρ 5 + b^6*ρ 6

def seventhRow (b E A : K[X]) (ρ : ℕ → K[X]) :=
  3*E^2*A*ρ 3 + 3*b*A^2*ρ 3 + (4*b*E^3+12*b^2*E*A)*ρ 4 +
    (10*b^3*E^2+5*b^4*A)*ρ 5 + 6*b^5*E*ρ 6 + b^7*ρ 7

set_option maxHeartbeats 1200000 in
theorem series_rows (hp : Bound (axis 0) P 3) (ρ : ℕ → K[X]) :
    coeffX (series P ρ 7) 5 = fifth (coeffX P 1) (coeffX P 2) (coeffX P 3) ρ ∧
    coeffX (series P ρ 7) 6 = sixth (coeffX P 1) (coeffX P 2) (coeffX P 3) ρ ∧
    coeffX (series P ρ 7) 7 = seventhRow (coeffX P 1) (coeffX P 2) (coeffX P 3) ρ := by
  have ho (j : ℕ) : coeffX (1:Plane K) j = if j = 0 then 1 else 0 := by
    simpa using coeffX_vertical (1:K[X]) j
  simp only [series,coeffX_add,coeffX_mul_vertical,coeffX_vertical]
  norm_num only [delta_pow hp,ho,fifth,sixth,seventhRow,pow_zero,ite_true,ite_false,zero_mul,
    mul_zero,add_zero,zero_add,one_mul,mul_one,Nat.reduceSub,Nat.reduceAdd,
    Nat.reduceEqDiff]
  constructor
  · ring
  constructor <;> ring

variable [CharZero K]

theorem seventh_zero (h₅ : fifth b E A ρ = 0) (h₆ : sixth b E A ρ = 0)
    (hb : b.eval z = 0) : (seventhRow b E A ρ).eval z = 0 := by
  have ht := congrArg (eval z) h₅
  have hu := congrArg (eval z) h₆
  by_cases he : E.eval z = 0
  · simp [seventhRow,hb,he]
  by_cases ha : A.eval z = 0
  · simp [seventhRow,hb,ha]
  have hr : (ρ 2).eval z = 0 := by
    simpa [fifth,hb,he,ha] using ht
  have hs : (ρ 3).eval z = 0 := by
    simpa [sixth,hb,hr,he] using hu
  simp [seventhRow,hb,hs]

theorem empty_rows (hp : Bound (axis 0) P 3) (hq : Bound (axis 0) Q 4)
    (hj : jac P Q = MvPolynomial.C J*x K^6) (hj' : J ≠ 0)
    (hd : derivative (border P) = d) (hn : d ≠ 0) (hr : ρ = numerator d (border Q)) :
    fifth (coeffX P 1) (coeffX P 2) (coeffX P 3) ρ = 0 ∧
    sixth (coeffX P 1) (coeffX P 2) (coeffX P 3) ρ = 0 ∧
    ∀ z, (coeffX P 1).eval z = 0 → d.eval z = 0 := by
  subst ρ
  obtain ⟨h₅,h₆,h₇⟩ := seventh hd hn rfl (numerator_step d (border Q)) hq hj
  obtain ⟨he,hf,hg⟩ := series_rows hp (numerator d (border Q))
  rw [he] at h₅
  rw [hf] at h₆
  rw [hg] at h₇
  refine ⟨h₅,h₆,fun z hz => ?_⟩
  have ht := congrArg (eval z) h₇.symm
  simpa [seventh_zero h₅ h₆ hz,hj'] using ht

end J2.AxisEight
