module

public import J2.TwoFortyFive.Reduced
public import J2.Eightfold.Binary
public import J2.Discriminant.Equations

/-! # Separating the two double roots and reading the five clock rows -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial TwoRoots Eightfold.Mother

variable {K : Type*} [Field K] {a b : K} {M G : Polynomial K} {m n : ℕ}

def balance (M G : Polynomial K) :=
  5*M*G-X*(derivative M*G+7*M*derivative G)

private theorem tighter {P : Polynomial K} (h : P.natDegree ≤ n) :
    (derivative P).natDegree ≤ n :=
  (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h)

theorem transport_two (hm : M.natDegree ≤ m) (hg : G.natDegree ≤ n)
    (hd : m+7*n=10) (hc : reducedClock ((X-C a)*(X-C b)) M G = 1) :
    (C a-C b)*balance (binary a b m M) (binary a b n G) = (1-X)^(m+n) := by
  let H := (X-C a)*(X-C b)
  have hh : H.natDegree ≤ 2 := by unfold H; compute_degree
  have he : C (5:K)*(derivative H*M*G)-C (1:K)*(H*derivative M*G)-
      C (7:K)*(H*M*derivative G) = 1 := by
    change reducedClock H M G = 1 at hc
    simp only [reducedClock] at hc
    simp only [map_one,map_ofNat]
    linear_combination hc
  have ht := congrArg (binary a b (2+m+n)) he
  rw [binary.sub,binary.sub,triple_form a b _ (tighter hh) hm hg,
    triple_form a b _ hh (tighter hm) hg,triple_form a b _ hh hm (tighter hg),binary.one,
    add_assoc,pow_add,show H = _ from rfl,pair_form,pair_derivative,map_one,map_ofNat,map_ofNat] at ht
  have hn : (m:Polynomial K)+7*n=10 := by
    have hv := congrArg (Nat.cast (R := Polynomial K)) hd
    push_cast at hv
    exact hv
  have hw : (1-X : Polynomial K) ≠ 0 := by
    intro h
    simpa using congrArg (eval (0:K)) h
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  unfold balance
  linear_combination ht -
    (C a-C b)*X*binary a b n G*binary.chain a b hm -
    7*(C a-C b)*X*binary a b m M*binary.chain a b hg +
    (C a-C b)*X*(1-X)*binary a b m M*binary a b n G*hn
theorem read_row {t : K} (h : C t*balance M G = (1-X)^4) (k : ℕ) :
    t*(∑ i ∈ Finset.range (k+1),
      (5-(i:K)-7*((k-i:ℕ):K))*M.coeff i*G.coeff (k-i)) =
      (-1:K)^(4-k)*(Nat.choose 4 k:K) := by
  have hu : balance M G =
      5*(M*G)-GD.radial M*G-7*(M*GD.radial G) := by
    unfold balance GD.radial
    ring
  have he := congrArg (fun p : Polynomial K => p.coeff k) h
  rw [hu,coeff_C_mul,coeff_sub,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,
    Discriminant.mul_coeff,Discriminant.mul_coeff,Discriminant.mul_coeff,
    show (1-X:Polynomial K) = C (-1)*(X+C (-1)) by simp; ring,
    mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow,show (-1:K)^4=1 by norm_num,one_mul] at he
  rw [← he]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GD.radial_coeff,GD.radial_coeff]
  ring

end J2.TwoFortyFive
