module

public import J2.MomentOrder.Probe

/-! # Separating the highest Taylor coefficients by products of linear factors -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical

variable {s : Finset K} {a : K → ℕ → K} {μ : K → ℕ}

/-- Separate the last nonzero coefficient at one center. -/
theorem separate (hz : z ∈ s) (ht : p ≤ d) (hn : a z p ≠ 0)
    (hl : μ z = p+1) (hb : ∀ t ∈ s, ∀ q ≤ d, μ t ≤ q → a t q = 0)
    (hw : ∀ g : K[X], g.natDegree < d →
      (∑ t ∈ s, ∑ q ∈ Finset.range (d+1), (g.comp (X+C t)).coeff q*a t q) = 0) :
    d < ∑ t ∈ s, μ t := by
  by_contra! hle
  let G := ∏ t ∈ s.erase z, (X-C t)^μ t
  let g := (X-C z)^p*G
  have hG : G.eval z ≠ 0 := by
    unfold G
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm)
  have hd : g.natDegree < d := by
    have hs := Finset.add_sum_erase s μ hz
    rw [hl] at hs
    apply natDegree_mul_le.trans_lt
    have hh : G.natDegree ≤ ∑ t ∈ s.erase z, μ t := by
      exact (natDegree_prod_le _ (fun t => (X-C t)^μ t)).trans
        (Finset.sum_le_sum fun t _ => by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  have he := hw g hd
  rw [Finset.sum_eq_single_of_mem z hz] at he
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))] at he
    · apply (mul_ne_zero _ hn) he
      simp only [g,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
        coeff_X_pow_mul',le_refl,ite_true,tsub_self,coeff_zero_eq_eval_zero,
        eval_comp,eval_add,eval_X,eval_C,zero_add]
      exact hG
    intro q hq hne
    rcases hne.lt_or_gt with h|h
    · simp only [g,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
        coeff_X_pow_mul',ite_eq_right (not_le_of_gt h),zero_mul]
    rw [hb z hz q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) (by omega),mul_zero]
  intro t he hne
  have hv : (X-C t)^μ t ∣ g := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun t => (X-C t)^μ t) (Finset.mem_erase.mpr ⟨hne,he⟩)) _
  have hu : X^μ t ∣ g.comp (X+C t) := by
    obtain ⟨L,hL⟩ := hv
    rw [hL,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    exact dvd_mul_right _ _
  refine Finset.sum_eq_zero fun q hq => ?_
  rcases lt_or_ge q (μ t) with h|h
  · rw [X_pow_dvd_iff.mp hu q h,zero_mul]
  rw [hb t he q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) h,mul_zero]

/-- If the first d tests vanish, some nonzero Taylor coefficient carries
at least the same proportion of tests as its share of the total degree. -/
theorem proportional {k : K → ℕ} (hs : ∑ t ∈ s, k t = m)
    (hk : ∀ t ∈ s, 0 < k t) (hz : z ∈ s) (ht : p ≤ d) (hn : a z p ≠ 0)
    (hw : ∀ g : K[X], g.natDegree < d →
      (∑ t ∈ s, ∑ q ∈ Finset.range (d+1), (g.comp (X+C t)).coeff q*a t q) = 0) :
    ∃ t ∈ s, ∃ q ≤ d, a t q ≠ 0 ∧ (d+1)*k t ≤ (q+1)*m := by
  let live (t : K) := ∃ q ≤ d, a t q ≠ 0
  let top (t : K) := Nat.findGreatest (fun q => a t q ≠ 0) d
  let μ (t : K) := if live t then top t+1 else 0
  have hg (t : K) : top t ≤ d := Nat.findGreatest_le _
  have hv (t : K) (h : live t) : a t (top t) ≠ 0 := by
    obtain ⟨q,hq,ha⟩ := h
    exact Nat.findGreatest_spec (P := fun q => a t q ≠ 0) hq ha
  have hb (t : K) (_ : t ∈ s) (q : ℕ) (hq : q ≤ d) (hl : μ t ≤ q) : a t q = 0 := by
    by_contra hn
    rw [show μ t = top t+1 from ite_eq_left (show live t from ⟨q,hq,hn⟩)] at hl
    exact Nat.not_lt_of_ge (show q ≤ top t from Nat.le_findGreatest hq hn) hl
  have h₀ : live z := ⟨_,ht,hn⟩
  have hd := separate hz (hg z) (hv z h₀) (show μ z = _ from ite_eq_left h₀) hb hw
  by_contra! he
  have hle (t : K) (h : t ∈ s) : μ t*m < (d+1)*k t := by
    unfold μ
    split
    · rename_i hl
      exact he t h _ (hg t) (hv _ hl)
    rw [zero_mul]
    exact Nat.mul_pos (by omega) (hk _ h)
  have hh := Finset.sum_lt_sum_of_nonempty ⟨z,hz⟩ hle
  rw [← Finset.mul_sum,← Finset.sum_mul,hs] at hh
  exact (Nat.mul_le_mul_right m hd).not_gt hh

end J2.MomentOrder
