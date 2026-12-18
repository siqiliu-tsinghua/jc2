module

public import J2.Seven360.Double.Finite

/-! # Simultaneous clearing of all finite moment poles -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors

variable {W L₁ : ℕ → K[X]}

omit [CharZero K] in
theorem FiniteRows.clear (h : FiniteRows D s W) (he : L' j*D = W j*A)
    (hj : j ≤ 12) (ha : A ≠ 0) (h₀ : X^A.natTrailingDegree ∣ L' j) :
    ∃ G, L' j*nodes s^pole j = G*A ∧ W j*nodes s^pole j = G*D := by
  have hD := h.ne
  by_cases hn : L' j = 0
  · rw [hn,zero_mul] at he
    have hw := (mul_eq_zero.mp he.symm).resolve_right ha
    exact ⟨0,by rw [hn,zero_mul,zero_mul],by rw [hw,zero_mul,zero_mul]⟩
  have hw : W j ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne (mul_ne_zero hn hD))
  have hn' := pow_ne_zero (pole j) (nodes_monic s).ne_zero
  have hd : A ∣ L' j*nodes s^pole j := by
    refine GD.dvd_of_orders ha fun t => ?_
    rw [rootMultiplicity_mul (mul_ne_zero hn hn')]
    by_cases ht : t = 0
    · subst t
      rw [row_order_zero,row_order_zero]
      exact (xt_of_dvd hn h₀).trans (Nat.le_add_right ..)
    have hh := congrArg (rootMultiplicity t) he
    rw [rootMultiplicity_mul (mul_ne_zero hn hD),rootMultiplicity_mul (mul_ne_zero hw ha)] at hh
    by_cases hm : t ∈ s
    · obtain ⟨d,u,a,v,hu,h₁,_,h₂⟩ := h.near t hm
      have hv := (at_degree h₁ hu).2
      have ht' := mul_ne_zero hw hn'
      have hs := xt_of_dvd (mt comp_X_add_C_eq_zero_iff.mp ht') (spotted (h₂ j hj))
      rw [← rootMultiplicity_eq_natTrailingDegree] at hv hs
      rw [rootMultiplicity_mul ht'] at hs
      omega
    have hz := h.away t ht hm
    omega
  obtain ⟨G,hg⟩ := hd
  refine ⟨G,hg.trans (mul_comm ..),?_⟩
  apply mul_left_cancel₀ ha
  linear_combination -nodes s^pole j*he+D*hg

omit [CharZero K] [IsAlgClosed K] in
theorem FiniteRows.point (h : FiniteRows D s W) (hz : z ∈ s)
    (he : ∀ j ≤ 12, W j*nodes s^pole j = L₁ j*D) :
    ∃ a, PoleRows a (fun j => (L₁ j).eval z) := by
  obtain ⟨d,u,a,v,hu,h₁,hv,h₂⟩ := h.near z hz
  have ht (j : ℕ) (hj : j ≤ 12) : (L₁ j).eval z = v j := by
    have h₃ := combine h₁ (index_zero ((L₁ j).comp (X+C z)))
    rw [Nat.add_zero,← mul_comp,mul_comm D,← he j hj,eval_comp,eval_add,eval_X,zero_add,eval_C] at h₃
    exact mul_left_cancel₀ hu (h₃.coeff.symm.trans (h₂ j hj).coeff)
  exact ⟨a,hv.nonzero,by rw [ht 4 (by decide),ht 1 (by decide),hv.four],
    by rw [ht 7 (by decide),ht 4 (by decide),hv.seven],
    by rw [ht 10 (by decide),ht 7 (by decide),hv.ten],
    by rw [ht 12 le_rfl,ht 9 (by decide),ht 6 (by decide),ht 3 (by decide),hv.next]⟩

end Double

end J2.Seven360
