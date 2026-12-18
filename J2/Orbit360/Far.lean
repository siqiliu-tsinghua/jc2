module

public import J2.Orbit360.Distance
public import J2.Orbit360.Amplitudes

/-! # Outer masses vanish even when their light sites coincide -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem Nest.cross (h : Nest f u S T x y t a d c) (hj : j ∈ u) (hi : i ∈ u) :
    j/(j-i) = O.subtype (x j-x 0)/O.subtype (x j-x i) := by
  conv_lhs =>
    lhs; rw [h.pair (h.root hj)]
  rw [h.affine _ (h.root hj) _ (h.root hi),mul_div_mul_left _ _ h.width]

theorem Nest.far_factors (h : Nest f u S T x y t a d c)
    (hm : Resolved M x y' (weight f) c b e) (hM : M = ClockReduction.fibre S (red x) (red x i))
    (hi : i ∈ u) (hi' : i ∉ T) {l : K} (hl : l ∈ T)
    (hj : j ∈ u.erase i) :
    (if j ∈ M then O.subtype e else 1)*(if j = l then (O.subtype d)⁻¹ else 1)*
        (j/(j-i)) ∈ O := by
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  have hs : i ∈ M := by rw [hM]; exact mem_fibre.mpr ⟨h.root hi,rfl⟩
  have hx := h.cross hj hi
  rw [hx]
  split
  · rename_i hm'
    have hh : l ∉ M := by
      rw [hM]
      rw [h.fibre] at hl
      exact fun he => h.other (h.root hi) hi'
        ((mem_fibre.mp he).2.symm.trans (mem_fibre.mp hl).2)
    have hv : x j-x i = e*(y' j-y' i) := by
      rw [hm.scale j hm',hm.scale i hs,add_sub_add_left_eq_sub,mul_sub]
    rw [ite_eq_right (show j ≠ l from fun h => hh (h ▸ hm')),mul_one,hv,map_mul,
      ← mul_div_assoc,mul_div_mul_left _ _ (subtype_ne hm.ne)]
    refine (quotient_red _ _ ?_).mem
    rw [map_sub,sub_ne_zero]
    exact fun he => hn (hm.distinct hm' hs he)
  rename_i hm'
  have hb : residue O (x j-x i) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    intro he
    exact hm' (by rw [hM]; exact mem_fibre.mpr ⟨h.root hj,he⟩)
  rw [one_mul]
  split
  · rename_i h₀
    subst l
    have hv : x j-x 0 = d*(y j-y 0) := by
      rw [h.close.scale j hl,h.close.scale 0 h.zero,add_sub_add_left_eq_sub,mul_sub]
    rw [hv,map_mul,← mul_div_assoc,inv_mul_cancel_left₀ (subtype_ne h.close.ne)]
    exact (quotient_red _ _ hb).mem
  rw [one_mul]
  exact (quotient_red _ _ hb).mem

theorem Nest.far [CharP (ResidueField O) 19] (h : Nest f u S T x y t a d c)
    (hi : i ∈ u) (hi' : i ∉ T) :
    Red O (mass u i) 0 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let M := ClockReduction.fibre S (red x) (red x i)
  have hh : red x i ∈ S.image (red x) := Finset.mem_image_of_mem _ (h.root hi)
  obtain ⟨hn,hh'⟩ := h.bound hi hi' (h.base.dvd hh) (rfl : M = _)
  obtain ⟨y',b,e,_,hm⟩ := h.base.resolve hn
  obtain ⟨l,hl,hl'⟩ := h.choose
  have hd : l ∈ u.erase i := Finset.mem_erase.mpr ⟨fun he => hi' (he ▸ hl'),hl⟩
  have hx : ((u.erase i) ∩ M).card = (u ∩ M).card-1 := by
    rw [show u.erase i ∩ M = (u ∩ M).erase i by ext; simp]
    exact Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨hi,mem_fibre.mpr ⟨h.root hi,rfl⟩⟩)
  have hv : ∏ j ∈ u.erase i, (if j ∈ M then O.subtype e else 1)*
      (if j = l then (O.subtype d)⁻¹ else 1)*(j/(j-i)) ∈ O :=
    prod_mem fun j hj => h.far_factors hm rfl hi hi' hl' hj
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_ite_mem _ _ (fun _ => O.subtype e),
    Finset.prod_ite_eq' _ _ (fun _ => (O.subtype d)⁻¹),ite_eq_left hd,
    Finset.prod_const,hx] at hv
  obtain ⟨v,hv⟩ := Red.exists_of_mem hv
  have hs := h.shape
  have hb := (compare_scales h.close hm (by omega) hh').mul hv
  rwa [zero_mul,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (subtype_ne hm.ne)),
    mul_inv_cancel₀ (subtype_ne h.close.ne),one_mul] at hb

end J2.Orbit360
