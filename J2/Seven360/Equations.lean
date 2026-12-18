module

public import J2.Seven360.Source
public import J2.Seven348.Triple.Equations

/-! # The cubic conditions with an affine correction to the primitive -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Triple GD

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {x t v : K}

theorem model_difference (f : Datum T M U B c)
    (ha : M.coeff 2-T.coeff 2 = a) (hb : 2*a*b = -(M.coeff 1-T.coeff 1)) :
    ∃ v, affineRow a b (a^3)⁻¹ M = affineRow a b (a^3)⁻¹ T+square v := by
  have hn : a ≠ 0 := ha ▸ f.apart
  let v := (a^3)⁻¹*(a*b^2+(M.coeff 1-T.coeff 1)*b+(M.coeff 0-T.coeff 0))
  have hp : M-T = C a*X^2+C (M.coeff 1-T.coeff 1)*X+C (M.coeff 0-T.coeff 0) := by
    rw [← ha,map_sub,map_sub,map_sub]
    have h₁ := cubic_form f.mother f.size
    have h₂ := cubic_form f.monic f.degree
    unfold cubic at h₁ h₂
    linear_combination h₁-h₂
  refine ⟨v,?_⟩
  rw [← sub_eq_iff_eq_add',affineRow,affineRow,← mul_sub,← sub_comp,hp,square]
  have he : C (a^3)⁻¹*C a^3 = 1 := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hn),map_one]
  have hh := congrArg C hb
  rw [map_mul,map_mul,map_ofNat,map_neg] at hh
  unfold v
  simp only [add_comp,mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add]
  linear_combination X^2*he+C (a^3)⁻¹*C a*X*hh

theorem normalized [CharP K 17] (f : Datum T M U B c) :
    ∃ (x t u v : K) (U B : K[X]),
      Datum (cubic x t u) (cubic x t u+square v) U B c := by
  let a := M.coeff 2-T.coeff 2
  let b := -(M.coeff 1-T.coeff 1)/(2*a)
  have ha : a ≠ 0 := f.apart
  have hh := inv_ne_zero (pow_ne_zero 3 ha)
  have hu := pow_ne_zero 2 ha
  obtain ⟨v,hv⟩ := model_difference f (rfl : M.coeff 2-T.coeff 2 = a)
    (b := b) (mul_div_cancel₀ _ (mul_ne_zero (number_ne (by decide)) ha))
  have he : (affineRow a b (a^3)⁻¹ M).coeff 2-(affineRow a b (a^3)⁻¹ T).coeff 2 = 1 := by
    rw [hv,coeff_add,add_sub_cancel_left,square,coeff_add,coeff_X_pow_self,coeff_C]
    simp
  have ht := change_monic (b := b) ha f.monic f.degree
  have hd := (change_degree ha hh b T).trans f.degree
  refine ⟨(affineRow a b (a^3)⁻¹ T).coeff 2,(affineRow a b (a^3)⁻¹ T).coeff 1,
    (affineRow a b (a^3)⁻¹ T).coeff 0,v,affineRow a b (a^2) U,affineRow a b (a^3)⁻¹ B,?_⟩
  rw [← cubic_form ht hd,← hv]
  refine ⟨ht,hd,change_monic ha f.mother f.size,(change_degree ha hh b M).trans f.size,
    by rw [he]; exact one_ne_zero,f.points.affine ha _ _,
    (change_degree ha hu b U).trans_le f.first,(change_degree ha hh b B).trans_le f.fifth,
    ?_,f.nonzero.imp_right (Or.imp (change_ne ha hu b) (change_ne ha hh b)),?_⟩
  · rw [change_twoFactor ha,change_degree ha hh]
    exact f.low
  intro y hy
  rw [change_value (a := a) (b := b) (y := y) rfl] at hy
  rw [change_twoFactor ha]
  exact (f.localAt _ ((mul_eq_zero.mp hy).resolve_left hh)).affine ha rfl rfl he

theorem Datum.fifth_form (f : Datum T M U B c) :
    ∃ b, B = C c*M+C b*T := by
  obtain ⟨b,hb⟩ := f.points.constant f.monic f.degree (U := B-C c*M)
    ((natDegree_sub_le ..).trans
      (max_le f.fifth ((natDegree_C_mul_le ..).trans f.size.le))) (fun z hz => by
      rw [eval_sub,eval_mul,eval_C,(f.localAt z hz).fifth,sub_self])
  exact ⟨b,sub_eq_iff_eq_add'.mp hb⟩

theorem Datum.clock_form {x t u v : K}
    (f : Datum (cubic x t u) (cubic x t u+square v) U B c) :
    cubic x t u ∣ derivative (cubic x t u)*square v^5-1 := by
  apply f.points.dvd f.monic f.degree
  intro z hz
  have he := (f.localAt z hz).difference (square_difference ..)
  rw [eval_add,hz,zero_add] at he
  rw [eval_sub,eval_mul,eval_pow,eval_one,he,sub_self]

theorem affine_remainder (p : Three T) (hm : T.Monic) (hd : T.natDegree = 3)
    (hu : U.natDegree ≤ 4) (he : ∀ z, T.eval z = 0 → U.eval z = 0) :
    ∃ d l : K, U = (C d+C l*X)*T := by
  obtain ⟨V,rfl⟩ := p.dvd hm hd he
  have hd' : V.natDegree ≤ 1 := by
    by_cases hv : V = 0
    · simp [hv]
    rw [natDegree_mul hm.ne_zero hv] at hu
    omega
  obtain ⟨l,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hd'
  exact ⟨d,l,by ring⟩

section
variable [CharP K 17]

theorem factor_drop (ft : T.Monic) (fm : M.Monic)
    (ht : T.natDegree = 3) (hm : M.natDegree = 3)
    (hd : D.natDegree < 15) (hl : (twoFactor 2 9 1 T M D).natDegree ≤ 9) :
    D.natDegree ≤ 4 := by
  by_contra! hn
  have h := twoFactor_top 2 9 1 T M D
  have hc := natDegree_mul_le (p := (X:K[X])) (q := twoFactor 2 9 1 T M D)
  rw [natDegree_X] at hc
  rw [coeff_eq_zero_of_natDegree_lt (by omega),ft.leadingCoeff,fm.leadingCoeff,ht,hm] at h
  have he := (mul_eq_zero.mp h.symm).resolve_right
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < D.natDegree)))
  have hz : (↑(2*D.natDegree:ℕ):K) = 30 := by
    push_cast at he ⊢
    linear_combination he
  have hp : (17:ℤ) ∣ (2*D.natDegree-30:ℤ) := by
    apply (CharP.intCast_eq_zero_iff K 17 _).mp
    push_cast at hz ⊢
    exact sub_eq_zero.mpr hz
  omega

theorem Datum.potential_value (f : Datum T M U B c) (hz : T.eval z = 0)
    (he : M.coeff 2-T.coeff 2 = 1) :
    (derivative T).eval z*(potential U).eval z = c := by
  have p := f.localAt z hz
  have hh := p.first
  rw [twoFactor] at hh
  simp only [eval_sub,eval_mul,eval_natCast,hz,mul_zero,zero_mul] at hh
  have hr := (f.localAt z hz).difference he
  rw [potential,eval_mul,eval_ofNat]
  have hp : (17:K) = 0 := CharP.cast_eq_zero _ 17
  apply mul_left_cancel₀ p.unit
  push_cast at hh
  linear_combination 8*hh+5*(derivative T).eval z*M.eval z*U.eval z*hp-c*M.eval z*hp

theorem Datum.remainder (f : Datum T M U B c) :
    ∃ k : K, (potential U-C k*(T*headPart T M)).natDegree ≤ 4 := by
  let k := (potential U).coeff 15
  have hu : (potential U).natDegree ≤ 15 := by
    rw [potential,← map_ofNat C (n := 13)]
    exact (natDegree_C_mul_le ..).trans f.first
  have hr := head_le f.degree f.size
  have hv := natDegree_mul_le (p := T) (q := headPart T M)
  rw [f.degree] at hv
  refine ⟨k,factor_drop f.monic f.mother f.degree f.size ?_ ?_⟩
  · apply GD.degree_drop _ _ (by decide : 0 < 15)
    · exact (natDegree_sub_le ..).trans (max_le hu ((natDegree_C_mul_le ..).trans (by omega)))
    rw [coeff_sub,coeff_C_mul,head_coeff f.monic f.mother f.degree f.size,mul_one]
    exact sub_self _
  rw [factor_sub,twoFactor_scale,potential,← map_ofNat C (n := 13),twoFactor_scale]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans f.low)
    ((natDegree_C_mul_le ..).trans ((head_low f.degree f.size).trans (by decide))))

theorem Datum.potential_form (f : Datum T M U B c) (he : M = T+square v)
    (ha : M.coeff 2-T.coeff 2 = 1) :
    ∃ k d l : K, potential U = C c*square v^5+T*(C k*headPart T M+C d+C l*X-C c*((square v^5)/ₘ T)) := by
  obtain ⟨k,hk⟩ := f.remainder
  let L := square v^5%ₘ T
  have hl : L.natDegree ≤ 4 := (natDegree_modByMonic_le _ f.monic).trans (by rw [f.degree]; decide)
  obtain ⟨d,l,hd⟩ := affine_remainder f.points f.monic f.degree (U := potential U-C k*(T*headPart T M)-C c*L)
    ((natDegree_sub_le ..).trans (max_le hk ((natDegree_C_mul_le ..).trans hl))) (by
      intro z hz
      have hv : L.eval z = (M.eval z)^5 := by
        have h := congrArg (Polynomial.eval z) (modByMonic_add_div (square v^5) T)
        rw [he,eval_add,hz,zero_add]
        simpa only [eval_add,eval_mul,hz,zero_mul,add_zero,eval_pow] using h
      simp only [eval_sub,eval_mul,hz,zero_mul,mul_zero,sub_zero,eval_C,hv]
      have hh := f.localAt z hz
      obtain ⟨_,_,_,w,_⟩ := hh.shape
      apply mul_left_cancel₀ (show (derivative T).eval z ≠ 0 by rw [w.simple]; exact w.unit)
      rw [mul_sub,f.potential_value hz ha,mul_left_comm,hh.difference ha,mul_one,sub_self,mul_zero])
  refine ⟨k,d,l,?_⟩
  unfold L at hd
  linear_combination hd + C c*(modByMonic_add_div (square v^5) T)

end

theorem Datum.laws [CharP K 17] (f : Datum T M U B c) (hz : T.eval z = 0)
    (ha : M.coeff 2-T.coeff 2 = 1) (hb : B = C c*M+C b*T) :
    Laws T M (potential U) z b c := by
  have p := f.localAt z hz
  have hd : GD.twoFactor 2 9 1 T M U = 4*GD.twoFactor 2 9 1 T M (potential U) := by
    have hh := congrArg (GD.twoFactor 2 9 1 T M) (four_potential U).symm
    rw [← map_ofNat C (n := 4),GD.twoFactor_scale,map_ofNat] at hh
    exact hh
  obtain ⟨ε,g,h,w,u,v,i,j,m⟩ := p.shape
  have h₁ := (mul_div_cancel₀ ((derivative M).eval z) p.unit).symm
  have h₂ := (mul_div_cancel₀ ((taylor z M).coeff 2) p.unit).symm
  have hk := (mul_div_cancel₀ (b*ε) p.unit).symm
  have hr := f.potential_value hz ha
  rw [w.simple] at hr
  have hl := m.scalar w p.unit hd p.first hb h₁ h₂ hr hk
  exact ⟨ε,g,h,_,_,_,w,h₁,h₂,hk,hr,hl.first,hl.second⟩

def correction (T V : K[X]) (a d c l : K) :=
  C a*headPart T (T+V)+C d+C l*X-C c*((V^5)/ₘ T)

/-- The nine scalar conditions are the remainders of three polynomials modulo T. -/
structure Equations (x t u v a d b c l : K) : Prop where
  nonzero : a ≠ 0 ∨ d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ l ≠ 0
  clock : cubic x t u ∣ derivative (cubic x t u)*square v^5-1
  first : let T := cubic x t u
    let V := square v
    T ∣ firstExpr X (derivative T) V (C c) (C b) (auxiliary T V) (correction T V a d c l)
  second : let T := cubic x t u
    let V := square v
    T ∣ secondExpr X (derivative T) V (slope x) (C c) (C b) (auxiliary T V)
      (derivative (correction T V a d c l))

theorem Datum.equations [CharP K 17]
    (f : Datum (cubic x t u) (cubic x t u+square v) U B c) : ∃ a d b l, Equations x t u v a d b c l := by
  obtain ⟨b,hb⟩ := f.fifth_form
  have he := square_difference x t u v
  obtain ⟨a,d,l,hd⟩ := f.potential_form (v := v) rfl he
  have hw (z : K) (hz : (cubic x t u).eval z = 0) :=
    laws_at (f.laws hz he hb) ((f.localAt _ hz).difference he) f.clock_form hd
  refine ⟨a,d,b,l,?_,f.clock_form,
    f.points.dvd f.monic f.degree (fun z hz => (hw z hz).1),
    f.points.dvd f.monic f.degree (fun z hz => (hw z hz).2)⟩
  by_contra! hh
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hh
  simp at hb hd
  have hu : U = 0 := by rw [← four_potential U,hd,mul_zero]
  exact f.nonzero.elim (fun h => h rfl) (fun h => h.elim (· hu) (· hb))

end J2.Seven360
