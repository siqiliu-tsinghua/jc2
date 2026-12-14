module

public import J2.ClockReduction.Sites

/-! # The numerator of the signed logarithmic derivative -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial

open scoped Classical

variable {ι R : Type*} [CommRing R] {s : Finset ι} {i : ι} {x : ι → R}
    {w : ι → ℤ} {c : R}

def numerator (s : Finset ι) (x : ι → R) (w : ι → ℤ) :=
  ∑ i ∈ s, C (w i:R)*sites (s.erase i) x

theorem sites_insert (x : ι → R) (hi : i ∉ s) :
    sites (insert i s) x = (X-C (x i))*sites s x := by
  rw [sites,Finset.prod_insert hi]
  rfl

theorem numerator_insert (x : ι → R) (w : ι → ℤ) (hi : i ∉ s) :
    numerator (insert i s) x w =
      C (w i:R)*sites s x + (X-C (x i))*numerator s x w := by
  rw [numerator,Finset.sum_insert hi,Finset.erase_insert hi,numerator,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  rw [Finset.erase_insert_of_ne hn.symm,sites_insert x (fun h => hi (Finset.mem_of_mem_erase h))]
  ring

theorem sites_affine (s : Finset ι) (x y : ι → R) (a d : R) (h : ∀ i ∈ s, x i = a+d*y i) :
    (sites s x).comp (C a+C d*X) = C (d^s.card)*sites s y := by
  rw [sites,prod_comp,sites,map_pow,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [sub_comp,X_comp,C_comp,h i hi,map_add,map_mul]
  ring

theorem numerator_affine (s : Finset ι) (x y : ι → R) (w : ι → ℤ)
    (a d : R) (h : ∀ i ∈ s, x i = a+d*y i) :
    (numerator s x w).comp (C a+C d*X) = C (d^(s.card-1))*numerator s y w := by
  rw [numerator,sum_comp,numerator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comp,C_comp,sites_affine _ _ y _ _ (fun j hj => h j (Finset.mem_of_mem_erase hj)),
    Finset.card_erase_of_mem hi,mul_left_comm]

theorem Signed.numerator_eq [IsDomain R] (h : Signed s x w c (C 1))
    (hi : Set.InjOn x s) (hs : 0 < s.card) : numerator s x w = C c := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : ↥s => x i)
    (fun i j h => Subtype.ext (hi i.property j.property h))
  · rintro ⟨i,ht⟩
    simp only [numerator,eval_sub,eval_finsetSum,eval_C]
    rw [Finset.sum_eq_single_of_mem i ht]
    · rw [eval_mul,eval_C,sites_gap,h i ht,eval_C,mul_one,sub_self]
    intro j _ hne
    rw [eval_mul,sites_eval x (Finset.mem_erase.mpr ⟨hne.symm,ht⟩),mul_zero]
  rw [Fintype.card_coe]
  apply (natDegree_sub_le _ _).trans_lt
  refine max_lt ((natDegree_sum_le_of_forall_le _ _ (n := s.card-1) ?_).trans_lt (by omega))
    (by rwa [natDegree_C])
  intro i ht
  apply (natDegree_C_mul_le _ _).trans
  rw [sites_degree,Finset.card_erase_of_mem ht]

theorem numerator_union {t : Finset ι} (x : ι → R) (w : ι → ℤ) (ht : Disjoint s t) :
    numerator (s ∪ t) x w = numerator s x w * sites t x + sites s x * numerator t x w := by
  induction s using Finset.induction_on with
  | empty => simp [numerator,sites]
  | @insert i s hi ih =>
    obtain ⟨hn,hs⟩ := Finset.disjoint_insert_left.mp ht
    have he : sites (s ∪ t) x = sites s x*sites t x := Finset.prod_union hs
    rw [Finset.insert_union,numerator_insert _ _ (by simp [hi,hn]),ih hs,he,
      numerator_insert x w hi,sites_insert x hi]
    ring

end J2.ClockReduction
