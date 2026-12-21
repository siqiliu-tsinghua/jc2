module

public import J2.ThreeNinetyOne.Eleven.TangentCoeff

/-! # Triangular elimination of the initial coefficients of a response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open GD

variable {s T : K[X]} {J : K}

theorem take_tail (hh : h.coeff 0 = 1) (hr : Response m n k h r s T J) :
    ∃ w, Tail m n k h (C (m*J)*T) (r.coeff 0) w := by
  have hl := hr.low
  rw [hh,one_pow,map_one,one_mul] at hl
  obtain ⟨w,hw⟩ := hl
  have hy : r = C (r.coeff 0)*h^m+X^n*w := by rw [← hw]; ring
  refine ⟨w,?_,?_⟩
  · have he := (Agree.refl (m:K[X])).mul hr.equation
    have hv : (m:K[X])*(h*s-GD.radial h*r) = X^n*shifted m n h w := by
      rw [show (m:K[X])*(h*s-GD.radial h*r) =
        h*GD.radial r-GD.radial h*((m:K[X])*r) by rw [hr.deriv]; ring,hy]
      exact reassemble h w (r.coeff 0) n m
    rw [Agree,hv,show (m:K[X])*(C J*X^n*T) = X^n*(C (m*J)*T) by
      rw [map_mul,map_natCast]; ring,← mul_sub,pow_add] at he
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero (R:=K)))).mp he
  intro j hj
  have he := congrArg (fun a : K[X] => a.coeff (j+n)) hw
  rw [coeff_sub,coeff_C_mul,coeff_X_pow_mul,coeff_eq_zero_of_natDegree_lt
    (hr.dr.trans_lt (by omega)),add_comm j n] at he
  rw [← he]
  ring

/-- Coefficient of the shifted equation once columns 0 through k-1 are removed. -/
def stripe (h w : K[X]) (m n k i : ℕ) :=
  ∑ j ∈ Finset.range (i-k+1), (((n+(i-j):ℕ):K)-((m*j:ℕ):K))*h.coeff j*w.coeff (i-j)

theorem stripe_zero (h w : K[X]) (m n i : ℕ) :
    stripe h w m n 0 i = (shifted m n h w).coeff i := by
  rw [stripe,Nat.sub_zero,shifted,coeff_sub,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l => h.coeff j*(GD.radial w+(n:K[X])*w).coeff l),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l => ((m:K[X])*GD.radial h).coeff j*w.coeff l),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_add,← C_eq_natCast,← C_eq_natCast,coeff_C_mul,coeff_C_mul,
    radial_coeff,radial_coeff,Nat.cast_add,Nat.cast_mul]
  ring

theorem stripe_diag (hh : h.coeff 0 = 1) (w : K[X]) (m n k : ℕ) :
    stripe h w m n k k = ((n+k:ℕ):K)*w.coeff k := by
  simp [stripe,hh]

theorem stripe_succ (h w : K[X]) (m n : ℕ) (hi : k < i) :
    stripe h w m n k i = stripe h w m n (k+1) i +
      (((n+k:ℕ):K)-((m*(i-k):ℕ):K))*h.coeff (i-k)*w.coeff k := by
  rw [stripe,stripe,Finset.sum_range_succ,show i-(k+1)+1 = i-k by omega,
    show i-(i-k) = k by omega]

def Upper (h w : K[X]) (m n k : ℕ) (a b : K) (g : ℕ → K) :=
  ∀ i, k ≤ i → i < 12 → a*g i = b*stripe h w m n k i

theorem Upper.step {g : ℕ → K} (H : Upper h w m n k a b g)
    (hh : h.coeff 0 = 1) (hk : k < 12) :
    Upper h w m n (k+1) a (b*((n+k:ℕ):K)) (peel h.coeff m n k g) := by
  intro i hi li
  have hx := H i (by omega) li
  have hy := H k le_rfl hk
  rw [stripe_succ h w m n (by omega : k < i)] at hx
  rw [stripe_diag hh] at hy
  rw [peel,back,ite_eq_left (by omega : k ≤ i)]
  linear_combination ((n+k:ℕ):K)*hx -
    ((((n+k:ℕ):K)-((m*(i-k):ℕ):K))*h.coeff (i-k))*hy

theorem stripe_second (ht : Tail 7 37 38 h T a w) (i : ℕ) :
    stripe h w 7 37 2 (2+i) = -a*7*high2 h.coeff i := by
  rw [stripe,Nat.add_sub_cancel_left,high2_eq,lastColumn,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have hf := far_coeff h (i-j)
  rw [ht.values _ (by omega),show 37+(2+i-j) = 39+(i-j) by omega,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_ofNat]
  change (39+((i-j:ℕ):K)-7*j)*h.coeff j*(-a*upper h (i-j)) = _
  linear_combination -a*h.coeff j*hf

theorem stripe_third (ht : Tail 6 31 33 h T a w) (i : ℕ) :
    stripe h w 6 31 3 (3+i) = -a*high3 h.coeff i := by
  rw [stripe,Nat.add_sub_cancel_left,high3,pow6_eq,acc_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [ht.values _ (by omega),show 31+(3+i-j) = 34+(i-j) by omega]
  ring

theorem second_rows [CharZero K] (hh : h.coeff 0 = 1)
    (hr : Response 7 37 38 h r s (secondDrive h u v z) J) (hi : i < 10) :
    J*low2 h.coeff u v z (2+i) = r.coeff 0*(37*38)*high2 h.coeff i := by
  obtain ⟨w,ht⟩ := take_tail hh hr
  have h₀ : Upper h w 7 37 0 (-7*J) 1 (force2 h.coeff u v z) := by
    intro j _ hj
    rw [force2_eq,stripe_zero,ht.eqn.coeff hj,coeff_C_mul,Nat.cast_ofNat]
    ring
  have he := ((h₀.step hh (by decide)).step hh (by decide)) (2+i) (by omega) (by omega)
  rw [stripe_second ht] at he
  unfold low2
  push_cast at he
  linear_combination -1/7 * he

theorem third_rows (hh : h.coeff 0 = 1)
    (hr : Response 6 31 33 h r s (thirdDrive h u v z) J) (hi : i < 9) :
    J*low3 h.coeff u v z (3+i) = -r.coeff 0*(31*32*33)*high3 h.coeff i := by
  obtain ⟨w,ht⟩ := take_tail hh hr
  have h₀ : Upper h w 6 31 0 J 1 (force3 h.coeff u v z) := by
    intro j _ hj
    rw [force3_eq,stripe_zero,ht.eqn.coeff hj,coeff_C_mul,Nat.cast_ofNat]
    ring
  have he := (((h₀.step hh (by decide)).step hh (by decide)).step hh (by decide))
    (3+i) (by omega) (by omega)
  rw [stripe_third ht] at he
  unfold low3
  push_cast at he
  linear_combination he

end Tangent

end J2.ThreeNinetyOne.Eleven
