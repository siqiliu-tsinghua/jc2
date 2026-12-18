module

public import J2.Twenty345.Variation.State

/-! # Coefficient extraction for the five point functional -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

namespace State
variable (h : State s x a)
include h

theorem distinct : Set.InjOn x s := by
  intro i hi j hj he
  by_contra hn
  have hz : gap s x i = 0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩)
    (sub_eq_zero.mpr he)
  exact h.unit (by rw [← h.value i hi,hz,mul_zero])

theorem nonzero : (sites s x).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero,sites,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have h₁ := left_ne_zero_of_mul ((h.value i hi).trans_ne h.unit)
  simpa using (show x i ≠ 0 from fun hh => h₁ (by rw [hh];simp))

theorem moment (hd : B.natDegree ≤ 4) :
    ∑ i ∈ s, x i^11*B.eval (x i) = a*B.coeff 4 := by
  have he : ∑ i ∈ s, C (x i^11*B.eval (x i))*sites (s.erase i) x = C a*B := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : ↥s => x i)
      (fun i j h' => Subtype.ext (h.distinct i.property j.property h'))
    · rintro ⟨i,hi⟩
      rw [eval_sub,eval_finsetSum,Finset.sum_eq_single_of_mem i hi,eval_mul,eval_C,
        sites_gap,eval_mul,eval_C]
      · linear_combination B.eval (x i)*h.value i hi
      intro j _ hne
      rw [eval_mul,sites_eval x (Finset.mem_erase.mpr ⟨hne.symm,hi⟩),mul_zero]
    rw [Fintype.card_coe,h.size]
    refine (natDegree_sub_le ..).trans_lt (max_lt
      ((natDegree_sum_le_of_forall_le _ _ (n := 4) ?_).trans_lt (by decide))
      ((natDegree_C_mul_le ..).trans_lt (by omega)))
    intro i hi
    exact (natDegree_C_mul_le ..).trans
      (by rw [sites_degree,Finset.card_erase_of_mem hi,h.size])
  have hh := congrArg (fun P : K[X] => P.coeff 4) he
  rw [finsetSum_coeff,coeff_C_mul] at hh
  rw [← hh]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : (sites (s.erase i) x).coeff 4 = 1 := by
    simpa [sites_degree,Finset.card_erase_of_mem hi,h.size] using
      (sites_monic (s.erase i) x).coeff_natDegree
  rw [coeff_C_mul,hs,mul_one]

theorem extract (hd : B.natDegree ≤ 16) :
    ∑ i ∈ s, x i^11*B.eval (x i) = a*(B*(X^17 /ₘ sites s x)).coeff 16 := by
  let F := sites s x
  let P := B /ₘ F
  let R := B %ₘ F
  let Q := X^17 /ₘ F
  let W := X^17 %ₘ F
  have hm : F.Monic := sites_monic ..
  have hf : F.natDegree = 5 := (sites_degree ..).trans h.size
  have hn : F ≠ 1 := fun he => by rw [he,natDegree_one] at hf; contradiction
  have hr : R.natDegree ≤ 4 := by
    have := natDegree_modByMonic_lt B hm hn
    change (B %ₘ F).natDegree ≤ 4;omega
  have hp : P.natDegree ≤ 11 := by unfold P;rw [natDegree_divByMonic _ hm,hf];omega
  have hw : W.natDegree ≤ 4 := by
    have := natDegree_modByMonic_lt (X^17) hm hn
    unfold W;omega
  have hq : Q.natDegree = 12 := by unfold Q;rw [natDegree_divByMonic _ hm,hf,natDegree_X_pow]
  have he : R+F*P = B := modByMonic_add_div _ _
  have he' : W+F*Q = X^17 := modByMonic_add_div _ _
  have hc : B*Q = R*Q+(X^17*P-W*P) := by
    linear_combination -Q*he+P*he'
  have hl : (X^17*P).coeff 16 = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right ..) _ (by decide : 16 < 17)
  have hg : Q.coeff 12 = 1 := by
    have := congrArg (fun p : K[X] => p.coeff 17) he'
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < 17),zero_add,
      coeff_mul_add_eq_of_natDegree_le hf.le hq.le,coeff_X_pow_self] at this
    rwa [show F.coeff 5 = 1 by rw [← hf,hm.coeff_natDegree],one_mul] at this
  change _ = a*(B*Q).coeff 16
  rw [hc,coeff_add,coeff_sub,hl,coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega : W.natDegree+P.natDegree < 16)),
    sub_zero,add_zero,coeff_mul_add_eq_of_natDegree_le hr hq.le,hg,mul_one,← h.moment hr]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : F.eval (x i) = 0 := sites_eval _ hi
  rw [← he,eval_add,eval_mul,hi',zero_mul,add_zero]

end State

end J2.Twenty345.Variation
