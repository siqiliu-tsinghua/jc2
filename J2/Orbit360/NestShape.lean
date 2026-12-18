module

public import J2.Orbit360.SignedShape

/-! # The normalized shape of the positive fibre -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem constant_numerator {ι : Type*} {V : Finset ι} {w : ι → ℤ}
    (Y : ι → K) (a : ℤ) (h : ∀ i ∈ V, w i = a) :
    numerator V Y w = C (a:K)*derivative (sites V Y) := by
  unfold numerator sites
  rw [derivative_prod_finset,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi,derivative_X_sub_C,mul_one]

theorem form_eq [CharP K 19] {ι : Type*} [Zero ι] {w : ι → ℤ} {V M : Finset ι}
    {Y : ι → K} {κ : K} (h₀ : Y 0 = 0)
    (hw : w 0 = 18) (hv : ∀ i ∈ V, w i = 3) (hm : ∀ i ∈ M, w i = -2)
    (hz : 0 ∉ V ∪ M) (hd : Disjoint V M)
    (he : numerator (insert 0 (V ∪ M)) Y w = C κ) :
    tripleForm (sites V Y) (sites M Y) = C κ := by
  have h19 : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  have h₁ : (19 : K[X]) = 0 := by rw [← map_ofNat C,h19,map_zero]
  rw [numerator_insert Y w hz,hw,h₀,numerator_union Y w hd,
    constant_numerator Y 3 hv,constant_numerator Y (-2) hm,
    show sites (V ∪ M) Y = sites V Y * sites M Y from Finset.prod_union hd] at he
  rw [← he,tripleForm]
  norm_num [map_ofNat]
  linear_combination -(sites V Y*sites M Y)*h₁

def centered (y : K → O) (i : K) := red y i-red y 0

theorem Nest.triple (h : Nest f u S T x y t a d c) [CharP (ResidueField O) 19]
    (ht : T.card = 8) (hv : (u ∩ T).card = 3) :
    ∃ q, q ≠ 0 ∧ sites (u ∩ T) (position y q) = cubic (ResidueField O) := by
  let V := u ∩ T
  let M := T \ insert 0 V
  have h₀ : 0 ∉ V := fun hh => h.light.nz (Finset.mem_inter.mp hh).1
  have hs : insert 0 V ⊆ T := Finset.insert_subset h.zero Finset.inter_subset_right
  have hm : M.card = 4 := by
    rw [show M = T \ insert 0 V by rfl,Finset.card_sdiff_of_subset hs,
      Finset.card_insert_of_notMem h₀,ht,hv]
  have hh (i) (hi : i ∈ M) : i ∉ insert 0 V := (Finset.mem_sdiff.mp hi).2
  have hz : 0 ∉ V ∪ M := fun hi => (Finset.mem_union.mp hi).elim h₀
    (fun h => hh _ h (Finset.mem_insert_self ..))
  have hd : Disjoint V M := Finset.disjoint_left.mpr fun i hi hj =>
    hh _ hj (Finset.mem_insert_of_mem hi)
  have hT : insert 0 (V ∪ M) = T := by
    rw [← Finset.insert_union,Finset.union_sdiff_of_subset hs]
  have hu (i) (hi : i ∈ V) : weight f i = 3 := by
    rw [weight,h.light.order _ (Finset.mem_inter.mp hi).1]; decide
  have hw (i) (hi : i ∈ M) : weight f i = -2 := by
    have he : i ∉ f.roots.toFinset := by
      rw [h.light.roots]
      intro hj
      apply hh i hi
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hj,(Finset.mem_sdiff.mp hi).1⟩)
    rw [GD.root_mem h.nonzero] at he
    rw [weight,Nat.eq_zero_of_not_pos he]; decide
  obtain ⟨κ,_,hκ⟩ := h.close.signed
  have he := numerator_affine T (red y) (centered y) (weight f) (red y 0) 1
    (fun i _ => by simp [centered])
  rw [hκ.numerator_eq h.close.distinct (by omega),C_comp,one_pow,map_one,one_mul,← hT] at he
  have hF := form_eq (show centered y 0 = 0 by simp [centered])
    (show weight f 0 = 18 by rw [weight,h.mixed.1]; decide) hu hw hz hd he.symm
  have hf : (sites V (centered y)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,sites,eval_prod,Finset.prod_ne_zero_iff]
    intro i hi
    obtain ⟨hu,ht⟩ := Finset.mem_inter.mp hi
    rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero,centered,sub_ne_zero]
    exact fun he => h.light.nz ((h.close.distinct ht h.zero he : i = 0) ▸ hu)
  obtain ⟨q,hq,hq'⟩ := triple_shape hF (sites_monic _ _) (sites_monic _ _)
    ((sites_degree ..).trans hv) ((sites_degree ..).trans hm) hf
  have ha := sites_affine V (centered y) (position y q) 0 q fun i _ => by
    rw [centered,position,zero_add,mul_div_cancel₀ _ hq]
  rw [map_zero,zero_add,hq',hv] at ha
  exact ⟨q,hq,mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 3 hq)) ha.symm⟩

end J2.Orbit360
