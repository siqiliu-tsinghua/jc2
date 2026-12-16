module

public import J2.Eightfold.Binary
public import J2.Discriminant.Equations

/-! # Transport of the reduced clock with arbitrary exponents -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b t : K} {H M G : K[X]} {m n A B D N : ℕ}

def reduced (A B D : ℕ) (H M G : K[X]) :=
  ((A:K[X])*derivative H*M-(B:K[X])*H*derivative M)*G-(D:K[X])*(H*M)*derivative G

def balance (A B D : ℕ) (M G : K[X]) : K[X] :=
  (A:K[X])*M*G-X*((B:K[X])*derivative M*G+(D:K[X])*M*derivative G)

private theorem tighter {P : Polynomial K} (h : P.natDegree ≤ n) :
    (derivative P).natDegree ≤ n :=
  (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h)

theorem transport (hm : M.natDegree ≤ m) (hg : G.natDegree ≤ n)
    (hd : B*m+D*n=2*A) (hc : reduced A B D ((X-C a)*(X-C b)) M G = 1) :
    (C a-C b)*balance A B D (binary a b m M) (binary a b n G) = (1-X)^(m+n) := by
  let H := (X-C a)*(X-C b)
  have hh : H.natDegree ≤ 2 := by unfold H; compute_degree
  have he : C (A:K)*(derivative H*M*G)-C (B:K)*(H*derivative M*G)-
      C (D:K)*(H*M*derivative G) = 1 := by
    change reduced A B D H M G = 1 at hc
    unfold reduced at hc
    simp only [map_natCast]
    linear_combination hc
  have ht := congrArg (binary a b (2+m+n)) he
  rw [binary.sub,binary.sub,triple_form a b _ (tighter hh) hm hg,
    triple_form a b _ hh (tighter hm) hg,triple_form a b _ hh hm (tighter hg),binary.one,
    add_assoc,pow_add,show H = _ from rfl,pair_form,pair_derivative,map_natCast,
    map_natCast,map_natCast] at ht
  have hn : (B:K[X])*m+D*n=2*A := by
    have hv := congrArg (Nat.cast (R := Polynomial K)) hd
    push_cast at hv
    exact hv
  have hw : (1-X : Polynomial K) ≠ 0 := by
    intro h
    simpa using congrArg (eval (0:K)) h
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  unfold balance
  linear_combination ht -
    B*(C a-C b)*X*binary a b n G*binary.chain a b hm -
    D*(C a-C b)*X*binary a b m M*binary.chain a b hg +
    (C a-C b)*X*(1-X)*binary a b m M*binary a b n G*hn

theorem read_balance (h : C t*balance A B D M G = (1-X)^N) (k : ℕ) :
    t*(∑ i ∈ Finset.range (k+1),
      ((A:K)-B*(i:K)-D*((k-i:ℕ):K))*M.coeff i*G.coeff (k-i)) =
      (-1:K)^N*((-1:K)^(N-k)*(Nat.choose N k:K)) := by
  have hu : balance A B D M G =
      (A:K[X])*(M*G)-(B:K[X])*(GD.radial M*G)-(D:K[X])*(M*GD.radial G) := by
    unfold balance GD.radial
    ring
  have he := congrArg (fun p : Polynomial K => p.coeff k) h
  rw [hu,coeff_C_mul,coeff_sub,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,coeff_natCast_mul,
    Discriminant.mul_coeff,Discriminant.mul_coeff,Discriminant.mul_coeff,
    show (1-X:Polynomial K) = C (-1)*(X+C (-1)) by simp; ring,
    mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow] at he
  rw [← he]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GD.radial_coeff,GD.radial_coeff]
  ring

end J2.TwoRoots
