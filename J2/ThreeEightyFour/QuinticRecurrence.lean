module

public import J2.ThreeEightyFour.QuinticSpecialize

/-! # Recurrence in the cubic variable over the residue field -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

/-- Read a polynomial at every third slot. -/
def third (p : K[X]) (i : ℕ) := p.coeff (3*i)

theorem sum_triples (f : ℕ → K) (n : ℕ) :
    ∑ j ∈ Finset.range (3*n), f j =
      ∑ j ∈ Finset.range n, (f (3*j)+f (3*j+1)+f (3*j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ]
    ring

def rule (m i : ℕ) (F G : ℕ → K) :=
  5*(i:K)*G i -
    ∑ j ∈ Finset.range i, (((m:K)+5)*(j+1)-5*i)*F (j+1)*G (i-(j+1))

variable [CharP K 43]

theorem third_rule {m : ℕ} (hf : f.coeff 0 = 1) (hg : G.coeff 0 = 1)
    (hs : ∀ j, ¬ 3 ∣ j → f.coeff j = 0) (h : GD.Agree n (G^5) (f^m))
    (hi : 3*i < n) : rule m i (third f) (third G) = 0 := by
  have hd := GD.theta_dvd (m := m) (n := 1) (f := f) h
  rw [GD.theta_power _ _ _ (by decide),GD.xpow_cancel
    (by rw [eval_pow,← coeff_zero_eq_eval_zero,hg,one_pow]; exact one_ne_zero)] at hd
  have he := X_pow_dvd_iff.mp hd (3*i) hi
  rw [GD.theta_recurrence m 5 _ (by rwa [← coeff_zero_eq_eval_zero]),sum_triples] at he
  have hx : ((3:ℕ):K) ≠ 0 := Good.natCast_nonzero (p := 43) (by decide) (by decide)
  apply mul_left_cancel₀ hx
  rw [mul_zero,rule,mul_sub,Finset.mul_sum]
  apply sub_eq_zero.mpr
  rw [sub_eq_zero] at he
  calc
    _ = _ := by
      have hu := he.symm
      push_cast at hu
      have hs' : (3:K)*(5*i*third G i) = 5*(3*i)*G.coeff (3*i) := by unfold third; ring
      rw [Nat.cast_ofNat,hs',hu]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hs (3*j+1) (by omega),hs (3*j+1+1) (by omega)]
      unfold third
      rw [Nat.mul_sub,Nat.mul_succ]
      ring

end J2.ThreeEightyFour.Quintic
