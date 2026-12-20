module

public import J2.Fourteen392.Paired

/-! # 远单根的带权留数在剩余域中消失 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem Paired29.cross (h : Paired29 f u S T x y t a d c) (hj : j ∈ u) (hi : i ∈ u) :
    j/(j-i) = O.subtype (x j-x 0)/O.subtype (x j-x i) := by
  conv_lhs =>
    lhs; rw [h.pair (h.root hj)]
  rw [h.affine _ (h.root hj) _ (h.root hi),mul_div_mul_left _ _ h.width]

theorem Paired29.subset (h : Paired29 f u S T x y t a d c) : T ⊆ S := by
  rw [h.fibre]
  exact fibre_sub _ _ _

theorem Paired29.gap_unit (h : Paired29 f u S T x y t a d c) :
    residue O (y 1-y 0) ≠ 0 := by
  rw [map_sub,sub_ne_zero]
  exact fun he => one_ne_zero (h.close.distinct h.one h.zero he : (1:K) = 0)

theorem Paired29.outside (h : Paired29 f u S T x y t a d c)
    (hi : i ∈ u) (hi' : i ∉ T) (hj : j ∈ T) :
    ∃ v, Red O ((O.subtype d)⁻¹*(i-j)⁻¹) v := by
  have hn : residue O (x i-x j) ≠ 0 := by
    rw [h.fibre] at hj
    rw [map_sub,sub_ne_zero]
    exact fun he => h.other (h.root hi) hi' (he.trans (mem_fibre.mp hj).2)
  have hs := h.single h.one
  have he : t*O.subtype d*O.subtype (y 1-y 0) = 1 := hs.symm
  have H := quotient_red (y 1-y 0) _ hn
  refine ⟨residue O (y 1-y 0)/residue O (x i-x j),?_⟩
  convert H using 1
  rw [h.affine _ (h.root hi) _ (h.subset hj),mul_inv,div_eq_mul_inv,← mul_assoc]
  rw [mul_comm (O.subtype d)⁻¹,← mul_inv,inv_eq_of_mul_eq_one_right he]

theorem Paired29.far_factors (h : Paired29 f u S T x y t a d c)
    (hm : Resolved M x y' (weight f) c b e) (hM : M = ClockReduction.fibre S (red x) (red x i))
    (hi : i ∈ u) (hi' : i ∉ T)
    (hj : j ∈ u.erase i) :
    (if j ∈ M then O.subtype e else 1)*(if j ∈ T then (O.subtype d)⁻¹ else 1)*
        (j/(j-i)) ∈ O := by
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  have hs : i ∈ M := by rw [hM]; exact mem_fibre.mpr ⟨h.root hi,rfl⟩
  have hx := h.cross hj hi
  rw [hx]
  split
  · rename_i hm'
    have hh : j ∉ T := by
      intro hl
      rw [hM] at hm'
      rw [h.fibre] at hl
      exact h.other (h.root hi) hi'
        ((mem_fibre.mp hm').2.symm.trans (mem_fibre.mp hl).2)
    have hv : x j-x i = e*(y' j-y' i) := by
      rw [hm.scale j hm',hm.scale i hs,add_sub_add_left_eq_sub,mul_sub]
    rw [ite_eq_right hh,mul_one,hv,map_mul,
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
  · rename_i hl
    have hv : x j-x 0 = d*(y j-y 0) := by
      rw [h.close.scale j hl,h.close.scale 0 h.zero,add_sub_add_left_eq_sub,mul_sub]
    rw [hv,map_mul,← mul_div_assoc,inv_mul_cancel_left₀ (subtype_ne h.close.ne)]
    exact (quotient_red _ _ hb).mem
  rw [one_mul]
  exact (quotient_red _ _ hb).mem

/-- A far group can have weight zero. Retain the four extra inverse
factors from the second multiple root when comparing the two scales. -/
theorem Paired29.far [CharP (ResidueField O) 29] (h : Paired29 f u S T x y t a d c)
    (hi : i ∈ u) (hi' : i ∉ T) :
    Red O (mass u i*((i-1)⁻¹)^4) 0 := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  let M := ClockReduction.fibre S (red x) (red x i)
  have hh : red x i ∈ S.image (red x) := Finset.mem_image_of_mem _ (h.root hi)
  obtain ⟨hn,hh'⟩ := h.bound hi hi' (h.base.dvd hh) (rfl : M = _)
  obtain ⟨y',b,e,_,hm⟩ := h.base.resolve hn
  have hd : u.erase i ∩ T = u ∩ T := by
    ext j
    simp only [Finset.mem_inter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => hi' (he ▸ h.2),h.1⟩,h.2⟩⟩
  have hx : ((u.erase i) ∩ M).card = (u ∩ M).card-1 := by
    rw [show u.erase i ∩ M = (u ∩ M).erase i by ext; simp]
    exact Finset.card_erase_of_mem (Finset.mem_inter.mpr
      ⟨hi,mem_fibre.mpr ⟨h.root hi,rfl⟩⟩)
  have hv : ∏ j ∈ u.erase i, (if j ∈ M then O.subtype e else 1)*
      (if j ∈ T then (O.subtype d)⁻¹ else 1)*(j/(j-i)) ∈ O :=
    prod_mem fun j hj => h.far_factors hm rfl hi hi' hj
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_ite_mem _ _ (fun _ => O.subtype e),
    Finset.prod_ite_mem _ _ (fun _ => (O.subtype d)⁻¹),hd,
    Finset.prod_const,Finset.prod_const,hx,inv_pow] at hv
  obtain ⟨v,hv⟩ := Red.exists_of_mem hv
  obtain ⟨b,hb⟩ := h.outside hi hi' h.one
  have hv' := hv.mul (hb.pow 4)
  rw [mul_pow,inv_pow] at hv'
  have hs := h.shape
  have hh₀ := (compare_powers h.close hm (by omega) hh').mul hv'
  rw [zero_mul] at hh₀
  convert hh₀ using 1
  have hd' := subtype_ne h.close.ne
  have he' := subtype_ne hm.ne
  rw [mass,pow_add]
  unfold M
  field_simp


end J2.Fourteen392
