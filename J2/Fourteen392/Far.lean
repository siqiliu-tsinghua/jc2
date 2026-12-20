module

public import J2.Fourteen392.Group

/-! # Distance products at all the far points -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem compare_powers {l k : ℕ}
    (ht : Resolved T x y w c a d) (hm : Resolved M x y' w c b e)
    (hn : 1 < T.card) (hl : (T.card-1)*l < (M.card-1)*k) :
    Red O (O.subtype d^k/(O.subtype e)^l) 0 := by
  obtain ⟨p,hp,hp'⟩ := ht.size
  obtain ⟨q,_,hq'⟩ := hm.size
  have ha : residue O p ≠ 0 := (residue_ne_zero_iff_isUnit p).mpr hp
  have he := subtype_ne hm.ne
  have h₀ : Red O (O.subtype e) 0 := ⟨_,rfl,hm.small⟩
  have hh := (h₀.pow ((M.card-1)*k-(T.card-1)*l)).mul (quotient_red (q^k) (p^k) (by rw [map_pow]; exact pow_ne_zero _ ha))
  rw [zero_pow (by omega : (M.card-1)*k-(T.card-1)*l ≠ 0),zero_mul] at hh
  apply Red.small_of_power (n := T.card-1) _ (by omega)
  convert hh using 1
  have h₁ := congrArg O.subtype (hp'.symm.trans hq')
  rw [map_mul,map_mul,map_pow,map_pow] at h₁
  have hp₁ := pow_ne_zero k (subtype_ne hp.ne_zero)
  rw [div_pow,← pow_mul,← pow_mul,mul_comm l,mul_comm k,pow_mul,← mul_div_assoc,map_pow,map_pow]
  apply (div_eq_div_iff (pow_ne_zero _ he) hp₁).mpr
  rw [← mul_pow,h₁,mul_pow,← pow_mul,mul_right_comm,← pow_add,Nat.sub_add_cancel hl.le]

theorem Group29.far_factors (h : Group29 f u S T x y t a d c)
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

theorem Group29.far [CharP (ResidueField O) 29] (h : Group29 f u S T x y t a d c)
    (hi : i ∈ u) (hi' : i ∉ T) :
    Red O (mass u i) 0 := by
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
  have hs := h.shape
  have hb := (compare_powers h.close hm (by omega) hh').mul hv
  rwa [zero_mul,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (subtype_ne hm.ne)),
    mul_inv_cancel₀ (pow_ne_zero _ (subtype_ne h.close.ne)),one_mul] at hb


end J2.Fourteen392
