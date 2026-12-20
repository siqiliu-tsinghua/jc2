module

public import J2.Fourteen392.Far
public import J2.Orbit360.Near

/-! # The surviving terms of the quartic -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem Group29.within (h : Group29 f u S T x y t a d c) (hi : i ∈ T) (hj : j ∈ T)
    (hn : j ≠ i) (hq : q ≠ 0) :
    Red O (j/(j-i)) (position y q j/(position y q j-position y q i)) := by
  have hb : residue O (y j-y i) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    exact fun he => hn (h.close.distinct hj hi he)
  have he := quotient_red (y j-y 0) _ hb
  rw [map_sub,map_sub] at he
  have ht := mul_ne_zero h.width (subtype_ne h.close.ne)
  rw [show j/(j-i) = O.subtype (y j-y 0)/O.subtype (y j-y i) by
    conv_lhs => lhs; rw [h.single hj]
    rw [h.diff hj hi,mul_div_mul_left _ _ ht]]
  rw [position,position,← sub_div,sub_sub_sub_cancel_right,div_div_div_cancel_right₀ hq]
  exact he

theorem Group29.across (h : Group29 f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T)
    (hj : j ∈ u) (hj' : j ∉ T) : Red O (j/(j-i)) 1 := by
  rw [h.fibre] at hi'
  have he := (mem_fibre.mp hi').2
  have hd : residue O (x j-x i) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    exact fun hh => h.other (h.root hj) hj' (hh.trans he)
  have hx : residue O (x j-x 0) = residue O (x j-x i) := by rw [map_sub,map_sub]; exact congrArg (_-·) he.symm
  rw [h.cross hj hi]
  have hr := quotient_red (x j-x 0) _ hd
  rwa [hx,div_self hd] at hr

theorem Group29.near (h : Group29 f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T)
    (hq : q ≠ 0) : Red O (mass u i) (bary (u ∩ T) (position y q) i) := by
  have ht : (u ∩ T).erase i = u.erase i ∩ T := by ext; simp
  rw [mass,bary,ht,← Finset.prod_ite_mem]
  refine prod_red fun j hj => ?_
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  split
  · rename_i hh; exact h.within hi' hh hn hq
  rename_i hh; exact h.across hi hi' hj hh


open FivePairs

theorem quartic_red {z : ResidueField O} (h : Quartic i) (hr : Red O i z) : Quartic z :=
  ((((((Red.ofNat O 231660).mul (hr.pow 4)).sub
    ((Red.ofNat O 23220).mul (hr.pow 3))).add
    ((Red.ofNat O 47115).mul (hr.pow 2))).sub
    ((Red.ofNat O 2832).mul hr)).add (Red.ofNat O 64)).of_eq_zero h

theorem Group29.reduce [CharP (ResidueField O) 29] (h : Group29 f u S T x y t a d c)
    {v : K → K} (hv : ∀ i ∈ u, v i^3 = mass u i^4)
    (hc : Quartic (2*(∑ i ∈ u, v i)^3)) (hq : q ≠ 0) :
    ∃ V : K → ResidueField O, (∀ i ∈ u ∩ T, V i^3 = bary (u ∩ T) (position y q) i^4) ∧
      Quartic (2*(∑ i ∈ u ∩ T, V i)^3) := by
  have hr (i : K) (hi : i ∈ u) : Red O (mass u i)
      (if i ∈ T then bary (u ∩ T) (position y q) i else 0) := by
    split
    · exact h.near hi (by assumption) hq
    exact h.far hi (by assumption)
  have hs (i : K) (hi : i ∈ u) : ∃ w, Red O (v i) w ∧
      w^3 = (if i ∈ T then bary (u ∩ T) (position y q) i else 0)^4 := by
    have hh := (hr i hi).pow 4
    rw [← hv i hi] at hh
    exact hh.root (by decide)
  choose! V hV he using hs
  refine ⟨V,fun i hi => ?_,?_⟩
  · obtain ⟨hu,ht⟩ := Finset.mem_inter.mp hi
    simpa only [ite_eq_left ht] using he i hu
  have ht : (∑ i ∈ u ∩ T, V i) = ∑ i ∈ u, V i := by
    refine Finset.sum_subset Finset.inter_subset_left fun i hi h' => ?_
    have hh := he i hi
    rw [ite_eq_right (fun h => h' (Finset.mem_inter.mpr ⟨hi,h⟩)),zero_pow (by decide)] at hh
    exact by_contra fun hn => pow_ne_zero 3 hn hh
  rw [ht]
  exact quartic_red hc ((Red.ofNat O 2).mul ((sum_red hV).pow 3))


end J2.Fourteen392
