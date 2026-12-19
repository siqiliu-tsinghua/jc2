module

public import J2.ThreeEightyFour.QuinticVector

/-! # Reading the matrix rows by convolution in the marker variable -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

namespace Linear
open Fit

def weighted (c : Slope) (p q : K[X]) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (c i (j-i):K)*q.coeff (j-i)*p.coeff i

theorem action {o d : ℕ} {v : ℕ → K} (h : Segment v o d p) (c : Slope)
    (F : ℕ → Form) (hq : ∀ z i, Form.eval (env f z) (spread F i) = q.coeff i) (j : ℕ) :
    Acts f v (block o d j c F) (weighted c p q j) := by
  apply Acts.total
  intro i hi
  split
  next he =>
    rw [← h.get i he.1]
    apply Acts.scale (Acts.slot _ _ (by have := h.room; omega))
    intro z
    have hx := hq z (j-i)
    rw [spread,ite_eq_left he.2] at hx
    rw [Form.eval_mul,Form.eval_int,hx]
  next he =>
    by_cases hi' : i < d
    · have hd : ¬ 3 ∣ j-i := fun hu => he ⟨hi',hu⟩
      have hx := hq 0 (j-i)
      rw [spread,ite_eq_right hd,Form.eval_ofNat,Nat.cast_zero] at hx
      rw [← hx,mul_zero,zero_mul]
      exact Acts.zero _ _
    · rw [h.out i (by omega),mul_zero]
      exact Acts.zero _ _

theorem shifted_coeff (p : K[X]) (d i : ℕ) :
    (shifted d p).coeff i = ((i:K)-d)*p.coeff i := by
  rw [shifted,coeff_sub,coeff_natCast_mul,← GD.radial,GD.radial_coeff,sub_mul]

theorem conv (p q : K[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ Finset.range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a*q.coeff b)]

theorem weighted_const (a : ℤ) (p q : K[X]) (j : ℕ) :
    weighted (fun _ _ => a) p q j = (a:K)*(q*p).coeff j := by
  rw [weighted,mul_comm q,conv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem weighted_jac (n j : ℕ) (f G p q : K[X]) :
    weighted (left n) p G j + weighted (right n) q f j =
      (variation n f G p q).coeff j := by
  have hn (p : K[X]) (a b i : ℕ) :
      (((a:K[X])-b)*p).coeff i = ((a:K)-b)*p.coeff i := by
    rw [sub_mul,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,sub_mul]
  rw [variation,mul_comm (shifted 15 f),mul_comm (5*f),coeff_sub,coeff_add,coeff_add,
    conv,conv,conv,conv,weighted,weighted,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (6:K[X]) = ↑(6:ℕ) by norm_num,show (5:K[X]) = ↑(5:ℕ) by norm_num,
    hn,hn,shifted_coeff,shifted_coeff,shifted_coeff,shifted_coeff,coeff_natCast_mul,
    coeff_natCast_mul]
  unfold left right
  push_cast
  ring

end Linear

end J2.ThreeEightyFour.Quintic
