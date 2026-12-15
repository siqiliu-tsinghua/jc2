module

public import J2.Cover.Cyclic
public import J2.Residue.FirstIndex

/-! # The odd cubic face and the two physical moments -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

/-- An odd cubic face on the quadratic cover. The source first
contributes at degree nine in the local parameter. -/
def cubic (z : K) : K[X] := X*(X^2-C (z^2))

structure Frame (A B : Plane K) (z J : K) : Prop where
  zn : z ≠ 0
  jn : J ≠ 0
  first : border A = cubic z^3
  second : border B = cubic z^5
  odd : Cover.Character 1 2 3 A
  source : localJac 3 5 A B = MvPolynomial.C J*x K^9

structure Input (A B : Plane K) (z J : K) : Prop extends Frame A B z J where
  first_moment : AtIndex B (A^2) 15 128 2 0
  second_moment : AtIndex A B 9 128 3 0

theorem degree (z : K) : (cubic z).natDegree = 3 := by
  have hm := monic_X_pow_sub_C (R := K) (z^2) (by decide : 2 ≠ 0)
  rw [cubic,monic_X.natDegree_mul hm,natDegree_X,natDegree_X_pow_sub_C]

theorem monic (z : K) : (cubic z).Monic :=
  monic_X.mul (monic_X_pow_sub_C _ (by decide : 2 ≠ 0))

theorem factor (z : K) : cubic z = X*(X-C z)*(X-C (-z)) := by
  rw [cubic,map_neg,map_pow]
  ring

theorem at_root (hz : z ≠ 0) [CharZero K] {t : K} (ht : (cubic z).IsRoot t) :
    (cubic z).rootMultiplicity t = 1 := by
  have hm := (monic z).ne_zero
  refine Nat.le_antisymm (le_of_not_gt ?_) ((rootMultiplicity_pos hm).mpr ht)
  intro h
  have he := ((one_lt_rootMultiplicity_iff_isRoot hm).mp h).2
  change (derivative (cubic z)).eval t = 0 at he
  norm_num [cubic,derivative_mul,derivative_pow] at he
  simp only [factor,IsRoot,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ht
  have hn : (2:K) ≠ 0 := by norm_num
  rcases ht with (rfl|rfl)|rfl
  · simp [hz] at he
  · apply mul_ne_zero hn (pow_ne_zero 2 hz)
    linear_combination he
  apply mul_ne_zero hn (pow_ne_zero 2 hz)
  linear_combination he

variable [CharZero K] [IsAlgClosed K]

theorem Frame.unweight (h : Frame A B z J) (hg : border G = C c) (hc : c ≠ 0)
    (h₁ : AtIndex B (G*A^2) 15 128 2 0) (h₂ : AtIndex A (G*B) 9 128 3 0) :
    Input A B z J := by
  have hj : Source A B 3 5 (-1) := ⟨_,h.source⟩
  refine ⟨h,?_,?_⟩
  · refine h₁.discard (by decide) (by decide) (by rw [h.second]; exact (monic z).pow _)
      (by rw [h.second,natDegree_pow,degree]) hc hg ?_
    rintro T v ⟨L,R,ht,rfl⟩
    by_contra hn
    have hs : PowerSource B (T*A^2) 5 6 (-1) := ⟨A,3,2,dvd_mul_left _ _,rfl,hj.swap⟩
    exact absurd (ht.power_global (by decide) (by decide) hn hs (by decide)) (by decide)
  refine h₂.discard (by decide) (by decide) (by rw [h.first]; exact (monic z).pow _)
    (by rw [h.first,natDegree_pow,degree]) hc hg ?_
  rintro T v ⟨L,R,ht,rfl⟩
  by_contra hn
  exact absurd (ht.power_global (by decide) (by decide) hn (hj.multiple T) (by decide))
    (by decide)

end J2.TripleSpectrum
