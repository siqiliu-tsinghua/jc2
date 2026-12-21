module

public import J2.Pair400.Supply

/-! # 反转固定点上的两个导数与非零源矛盾 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

def fixed (K : Type*) [Field K] : Plane K →+* K := atPair (RingHom.id K) (-1) 0

theorem fixed_zero [CharZero K] (h : Band 3 P) (he : reverseAt 3 P = P) :
    fixed K (radial 15 P) = 0 ∧ fixed K (pderiv 1 P) = 0 := by
  have hp : Bound (dir 1 1) P 30 := h.cap
  change reindex (dir 1 1) 30 1 P = P at he
  have hn : (-1:K) ≠ 0 := by norm_num
  have hr := congrArg (atPair (RingHom.id K) (-1) 0) (hp.reindex_radial 1)
  rw [he,at_reindex hp.euler _ hn] at hr
  have hd := congrArg (atPair (RingHom.id K) (-1) 0) (reindex_partial (dir 1 1) 30 1 P)
  rw [he,at_reindex (hp.partial 1) _ hn] at hd
  norm_num [fixed,dir,radial,weightedEuler,map_ofNat] at hr hd ⊢
  constructor
  · apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination hr
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination hd

theorem fixed_contra [CharZero K] (h : Band 3 P) (he : reverseAt 3 P = P)
    (hj : J ≠ 0) (hr : localJac 15 20 P Q = MvPolynomial.C J*x K^31*(1-x K)^7) : False := by
  obtain ⟨h₀,h₁⟩ := fixed_zero h he
  have ht := congrArg (fixed K) hr
  rw [localJac,map_sub,map_mul,map_mul,h₀,h₁,zero_mul,zero_mul,sub_zero] at ht
  apply (show fixed K (MvPolynomial.C J*x K^31*(1-x K)^7) ≠ 0 from ?_) ht.symm
  norm_num [fixed,hj]
end J2.Pair400
