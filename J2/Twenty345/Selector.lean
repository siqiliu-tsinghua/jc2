module

public import J2.Twenty345.Short

/-! # A linear factor turns the second row of weights into a constant numerator -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Minors Poles
variable {K : Type*} [Field K] {s : Finset K} {w : K → K}

theorem four_interpolate (hs : s.card = 5) (h : InitialMoments s w 4)
    (hw : ∃ i ∈ s, w i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ i ∈ s, w i*(derivative (nodes s)).eval i = c := by
  obtain ⟨z,hz,hw⟩ := hw
  have hn : interp s w 0 ≠ 0 := by
    intro he
    have ht := interp_eval (w := w) hz
    rw [he,eval_zero] at ht
    exact mul_ne_zero hw (nodes_simple hz) ht.symm
  have hd : (interp s w 4).natDegree ≤ s.card-1 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    apply (natDegree_C_mul_le _ _).trans
    rw [nodes_degree,Finset.card_erase_of_mem hi]
  rw [← interp_shift h,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,hs] at hd
  have he := eq_C_of_natDegree_eq_zero (p := interp s w 0) (by omega)
  refine ⟨_,?_,fun i hi => (interp_eval hi).symm.trans (by rw [he,eval_C])⟩
  intro hc
  rw [hc,map_zero] at he
  exact hn he

theorem Short.selector (h : Short (moment s w)) (hs : s.card = 5)
    (hw : ∀ i ∈ s, w i ≠ 0) :
    ∃ U : K[X], U.natDegree ≤ 1 ∧ (moment s w 0 = 0 ↔ U = 1) ∧
      ∃ c : K, c ≠ 0 ∧ ∀ i ∈ s, U.eval i*w i*(derivative (nodes s)).eval i = c := by
  by_cases he : moment s w 0 = 0
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    refine ⟨1,by simp,iff_of_true he rfl,?_⟩
    simpa only [eval_one,one_mul] using four_interpolate hs (h.start he) ⟨i,hi,hw i hi⟩
  obtain ⟨t,ht⟩ := h.ratio he
  have hm : InitialMoments s (fun i => (X-C t).eval i*w i) 4 := by
    intro j hj
    have hx : moment s w (j+1)-t*moment s w j = 0 := by
      rw [ht _ hj,ht j hj.le,pow_succ]; ring
    rw [moment,moment,Finset.mul_sum,← Finset.sum_sub_distrib] at hx
    refine (Finset.sum_congr rfl (fun i (_ : i ∈ s) => ?_)).trans hx
    simp only [eval_sub,eval_X,eval_C,pow_succ]; ring
  refine ⟨X-C t,by simp,iff_of_false he (fun hh => by
    have := congrArg natDegree hh; simp at this),four_interpolate hs hm ?_⟩
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  by_cases hit : i = t
  · exact ⟨j,hj,mul_ne_zero (by simp [← hit,sub_ne_zero.mpr hij.symm]) (hw _ hj)⟩
  exact ⟨i,hi,mul_ne_zero (by simp [sub_ne_zero.mpr hit]) (hw _ hi)⟩

open Residue Hankel
variable [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {m : K → ℕ} {u c : K}
    {z v : K} {G W : Plane K} {i j : ℕ} {α a : K → K}

theorem Input.selector (h : Input P Q R f J) (b : Spots P Q f J α a) (ht : Moments P Q T) :
    ∃ U : K[X], U.natDegree ≤ 1 ∧ (principalDet (forward T 40) 6 = 0 ↔ U = 1) ∧
      ∃ c : K, c ≠ 0 ∧ ∀ i ∈ group f 3,
        U.eval i*curved f a i*(derivative (nodes (group f 3))).eval i = c := by
  have hs : Short (moment (group f 3) (curved f a)) := fun n hl hr => (h.gap b ht hl hr).2
  have hw (i) (hi : i ∈ group f 3) : curved f a i ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (nodes_simple hi)) (by
      have := b _ hi
      norm_num [second,this.ne,this.unit])
  obtain ⟨U,hU,he,hc⟩ := hs.selector h.profile.1 hw
  refine ⟨U,hU,Iff.trans ?_ he,hc⟩
  obtain ⟨d,hd,hh⟩ := h.lead b ht 1
  have hl := hh.coeff
  rw [Matrix.det_fin_one] at hl
  change (principalDet (forward T 40) 6).coeff 39 = d*moment _ _ 0 at hl
  constructor
  · intro hx
    rw [hx,coeff_zero] at hl
    exact (mul_eq_zero.mp hl.symm).resolve_left hd
  intro hz
  rw [hz,mul_zero] at hl
  ext k
  rw [coeff_zero]
  rcases lt_trichotomy k 39 with hk|rfl|hk
  · exact (hh.smaller hk).coeff
  · exact hl
  exact coeff_eq_zero_of_natDegree_lt ((bound h.toData ht 5).trans_lt hk)

end J2.Twenty345
