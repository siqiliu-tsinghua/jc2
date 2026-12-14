module

public import J2.TwoRoots.Binary
public import J2.Eightfold.MotherAffine

/-! # The mother clock in the coordinate separating the heavy roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial TwoRoots

variable {K : Type*} [Field K] {a b : K} {M G H : Polynomial K} {m n : ℕ}

def radialClock (M G : Polynomial K) :=
  13*M*G-X*(derivative M*G+3*M*derivative G)

theorem pair_form (a b : K) :
    binary a b 2 ((X-C a)*(X-C b)) = (C a-C b)^2*X := by
  rw [show 2=1+1 from rfl,binary.mul a b (m := 1) (n := 1)
    (by rw [natDegree_X_sub_C]) (by rw [natDegree_X_sub_C]),
    binary.sub,binary.sub,binary.linear,binary.const,binary.const]
  ring

theorem pair_derivative (a b : K) :
    binary a b 2 (derivative ((X-C a)*(X-C b))) = (C a-C b)*(1+X)*(1-X) := by
  rw [derivative_mul,derivative_sub,derivative_sub,derivative_X,derivative_C,derivative_C,
    sub_zero,one_mul,mul_one,binary.add,binary.sub,binary.sub,binary.const,binary.const,
    show binary a b 2 X = (C a-C b*X)*(1-X) by simpa using binary.term a b 2 1 1]
  ring

theorem triple_form (a b d : K) (hh : H.natDegree ≤ 2) (hm : M.natDegree ≤ m)
    (hg : G.natDegree ≤ n) :
    binary a b (2+m+n) (C d*(H*M*G)) =
      C d*(binary a b 2 H*binary a b m M*binary a b n G) := by
  have ht := natDegree_mul_le.trans (Nat.add_le_add hh hm)
  rw [binary.scale a b (natDegree_mul_le.trans (Nat.add_le_add ht hg)),
    binary.mul a b ht hg,binary.mul a b hh hm]

private theorem tighter {P : Polynomial K} (h : P.natDegree ≤ n) :
    (derivative P).natDegree ≤ n :=
  (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h)

theorem transport_pair (hm : M.natDegree ≤ m) (hg : G.natDegree ≤ n)
    (hd : m+3*n=26) (hc : clockOp ((X-C a)*(X-C b)) M G = 1) :
    (C a-C b)*radialClock (binary a b m M) (binary a b n G) = (1-X)^(m+n) := by
  let H := (X-C a)*(X-C b)
  have hh : H.natDegree ≤ 2 := by unfold H; compute_degree
  have he : C (13:K)*(derivative H*M*G)-C (1:K)*(H*derivative M*G)-
      C (3:K)*(H*M*derivative G) = 1 := by
    change clockOp H M G = 1 at hc
    simp only [clockOp] at hc
    simp only [map_one,map_ofNat]
    linear_combination hc
  have ht := congrArg (binary a b (2+m+n)) he
  rw [binary.sub,binary.sub,triple_form a b _ (tighter hh) hm hg,
    triple_form a b _ hh (tighter hm) hg,triple_form a b _ hh hm (tighter hg),binary.one,
    add_assoc,pow_add,show H = _ from rfl,pair_form,pair_derivative,map_one,map_ofNat,map_ofNat] at ht
  have hn : (m:Polynomial K)+3*n=26 := by
    have hv := congrArg (Nat.cast (R := Polynomial K)) hd
    push_cast at hv
    exact hv
  have hw : (1-X : Polynomial K) ≠ 0 := by
    intro h
    simpa using congrArg (eval (0:K)) h
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  unfold radialClock
  linear_combination ht -
    (C a-C b)*X*binary a b n G*binary.chain a b hm -
    3*(C a-C b)*X*binary a b m M*binary.chain a b hg +
    (C a-C b)*X*(1-X)*binary a b m M*binary a b n G*hn

end J2.Eightfold.Mother
