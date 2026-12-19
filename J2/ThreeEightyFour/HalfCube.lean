module

public import J2.ThreeEightyFour.HalfRead

/-! # Excluding the cubic power case by its two linear charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

omit [CharP K 19] in
theorem Bad.of_agree (h : Agree 16 f g) (hf : Bad f) : Bad g := by
  rw [Bad,h.coeff (by decide : 12 < 16),h.coeff (by decide : 13 < 16),
    h.coeff (by decide : 14 < 16),h.coeff (by decide : 15 < 16)] at hf
  exact hf

theorem Bad.drop (h : f = U^19*T) (hu : U.coeff 0 = 1) (hb : Bad f) : Bad T := by
  apply hb.of_agree
  rw [h]
  have hx : X ∣ U-1 := by
    rw [X_dvd_iff,coeff_sub,hu,coeff_one_zero,sub_self]
  have hw : Agree 19 (U^19) 1 := by
    have hg := pow_dvd_pow_of_dvd hx 19
    rw [sub_pow_char,one_pow] at hg
    exact hg
  simpa only [one_mul] using (hw.lower (by decide : 16 ≤ 19)).mul (.refl T)

omit [CharP K 19] in
theorem degree_linear (h : a ≠ 0) : (linear a).natDegree = 1 := by
  rw [linear,add_comm,natDegree_add_eq_left_of_natDegree_lt] <;>
    simp [natDegree_C_mul h]

theorem contract_seventh (ht : T.coeff 0 = 1) (dt : T.natDegree ≤ 4) (hb : (T^7).coeff 19 = b^19) :
    contract 19 (1^11*T^7) = twist (quad b 0) := by
  rw [one_pow,one_mul,quad,map_zero,zero_mul,add_zero]
  ext i
  rw [twist,coeff_map,coeff_contract (by decide : 19 ≠ 0)]
  match i with
  | 0 => rw [zero_mul,unit_origin_pow ht,linear_zero,map_one]
  | 1 => simp [linear,coeff_one,frobenius_def,hb]
  | i+2 =>
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)]
    simp [linear,coeff_one]

omit [CharP K 19] in
theorem expand_cube (a : K) : linear a^3 = top (3*a) (3*a^2) (a^3) := by
  simp only [linear,top,quad,map_mul,map_ofNat,map_pow]
  ring

variable [IsAlgClosed K]

theorem Cubics.cube (q : Cubics f g l A B) (ha : A = linear a^3) (hf : f = linear a^19*T)
    (ht : T.coeff 0 = 1) (dt : T.natDegree ≤ 4) (bad : Bad (f^10)) : False := by
  obtain ⟨b,hb,he⟩ := cube_shape q ha hf ht dt
  have hb' := bad.drop (T := T^10) (U := linear a^10) (by rw [hf]; ring)
    (unit_origin_pow (linear_zero _) _)
  have hbad : Bad ((1:K[X])^13*T^10) := by rw [one_pow,one_mul]; exact hb'
  obtain ⟨d,hd⟩ := q.shift
  let u := a^3-d
  have hB : B = top (3*a) (3*a^2) u := by
    rw [ha,expand_cube,top] at hd
    unfold u top
    rw [map_sub]
    linear_combination -hd
  have hs := contract_seventh ht dt he
  by_cases h : b = 0
  · subst b
    have he' : T = top (3*a) (3*a^2) u := by rw [hb,hB]; simp [linear]
    obtain ⟨h₁,h₂⟩ := test5 rfl he' hs hbad
    apply q.live
    rw [hf,he',h₁,h₂]
    simp [top,quad,linear]
  have hd' := dt
  rw [hb,natDegree_mul (ne_zero q.b0) (pow_ne_zero _ (linear_ne _)),natDegree_pow,
    degree_linear h] at hd'
  have hu : u = 0 := by
    have he₃ := coeff_eq_zero_of_natDegree_lt (show B.natDegree < 3 by omega)
    rw [hB,(coeffs _ _ _).2.2.2] at he₃
    exact he₃
  have he' : T = quad (3*a) (3*a^2)*linear b^2 := by
    rw [hb,hB,hu,top,map_zero,zero_mul,add_zero]
  obtain ⟨h₁,h₂⟩ := test6 rfl he' hs hbad
  apply q.live
  rw [hf,he',h₁,h₂]
  simp [quad,linear]

end J2.ThreeEightyFour.Half
