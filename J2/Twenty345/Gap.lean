module

public import J2.Twenty345.Block

/-! # Three consecutive zero determinants -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}
variable {n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem vanish {i : ℕ} (hh : At i A v) (hd : A.natDegree < i) : A = 0 ∧ v = 0 := by
  have hz : A = 0 := by
    ext k
    rw [coeff_zero]
    rcases lt_or_ge k i with hk|hk
    · exact (hh.smaller hk).coeff
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_le hk)
  exact ⟨hz,by rw [← hh.coeff,hz,coeff_zero]⟩

namespace Input
variable (h : Input P Q R f J) (b : Spots P Q f J α a)
include h b

omit [IsAlgClosed K] h in
theorem top_ne : (Matrix.diagonal (top (group f 3) (first f a))).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  exact mul_ne_zero (pow_ne_zero _ (nodes_eval (by simp)))
    (by have := b _ r.property; norm_num [first,this.ne,this.unit])

theorem lead (ht : Moments P Q T) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ At (30+n*9) (principalDet (forward T 40) (5+n))
      (c*(hank (moment (group f 3) (curved f a)) n).det) := by
  let s := group f 3
  have hs : s.card = 5 := h.profile.1
  let e := Fintype.equivFinOfCardEq (α := Index s n) (show Fintype.card (Index s n) = n+4+1 by
    simp only [Index,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,hs];omega)
  obtain ⟨D,hD,B,hB,he⟩ := (forward_table (N := 128) ht).moving e (basis s n α)
    (fun r => by rw [show n+4+1 = s.card+n by omega]; exact basis_low α r) (basis_free s n α)
  have hh := h.core b rfl hD
  rw [he] at hh
  obtain ⟨ha,hc⟩ := unit_at hB hh
  refine ⟨_,div_ne_zero (top_ne b) hB,?_⟩
  rw [show 5+n = n+4+1 by omega,div_mul_eq_mul_div,← hc,mul_div_cancel_left₀ _ hB]
  exact ha

theorem gap (ht : Moments P Q T) (hl : 2 ≤ n) (hr : n ≤ 4) :
    principalDet (forward T 40) (5+n) = 0 ∧
    (hank (moment (group f 3) (curved f a)) n).det = 0 := by
  obtain ⟨c,hc,hh⟩ := h.lead b ht n
  have hd := bound h.toData ht (4+n)
  rw [show 4+n+1 = 5+n by omega] at hd
  obtain ⟨hz,he⟩ := vanish hh (hd.trans_lt (by interval_cases n <;> decide))
  exact ⟨hz,(mul_eq_zero.mp he).resolve_left hc⟩

omit b in
theorem three_zero (ht : Moments P Q T) :
    principalDet (forward T 40) 7 = 0 ∧ principalDet (forward T 40) 8 = 0 ∧
    principalDet (forward T 40) 9 = 0 := by
  obtain ⟨α,a,b⟩ := h.spots
  exact ⟨(h.gap b ht (n := 2) (by decide) (by decide)).1,
    (h.gap b ht (n := 3) (by decide) (by decide)).1,
    (h.gap b ht (n := 4) (by decide) (by decide)).1⟩

end Input

end J2.Twenty345
