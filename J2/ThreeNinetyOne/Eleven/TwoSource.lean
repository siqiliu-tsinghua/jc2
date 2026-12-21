module

public import J2.ThreeNinetyOne.Eleven.Compact

/-! # The homogeneous second response cannot occur at two distinct positions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


theorem lin_nat (ha : a ≠ 0) : (L a).natDegree = 1 := by
  rw [show L a = (X-C (place a))*C a by
    rw [linear,sub_mul,← map_mul,place,neg_mul,inv_mul_cancel₀ ha,map_neg,map_one]
    ring, natDegree_mul (X_sub_C_ne_zero _) (C_ne_zero.mpr ha),
    natDegree_X_sub_C,natDegree_C,Nat.add_zero]

theorem quad_factors [IsAlgClosed K] (ht : t.coeff 0 = 1)
    (hd : t.natDegree ≤ 2) (hl : 1 ≤ t.natDegree) :
    ∃ b c, b ≠ 0 ∧ t = L b*L c := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root t (by
    rw [degree_eq_natDegree (ne_zero ht)]
    exact_mod_cast (show t.natDegree ≠ 0 by omega))
  have hn : x ≠ 0 := by
    rintro rfl
    rw [IsRoot,← coeff_zero_eq_eval_zero,ht] at hx
    exact one_ne_zero hx
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  let p := C (-x)*q
  have he : t = L (-x⁻¹)*p := by
    rw [linear_at hn,show p = C (-x)*q from rfl, mul_assoc,← mul_assoc (C _),
      ← map_mul,neg_mul_neg,inv_mul_cancel₀ hn,map_one,one_mul,hq]
  rw [he,mul_coeff_zero,linear_zero,one_mul] at ht
  have hb := neg_ne_zero.mpr (inv_ne_zero hn)
  rw [he,natDegree_mul (linear_ne _) (ne_zero ht),lin_nat hb] at hd
  refine ⟨_,p.coeff 1,hb,he.trans ?_⟩
  have hp := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 by omega)
  exact congrArg (L (-x⁻¹)*·) (by simpa [Finset.sum_range_succ,ht,linear] using hp)

theorem other_pole [IsAlgClosed K] (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (hl : 1 ≤ t.natDegree) (hn : t.eval (place a) ≠ 0) (k : ℕ) :
    ∃ b m, b ≠ 0 ∧ a ≠ b ∧ t.eval (place b) = 0 ∧ (m = 1 ∨ m = 2) ∧
      PoleAt (L a^k*t) b m := by
  obtain ⟨b,c,hb,rfl⟩ := quad_factors ht hd hl
  have hab : a ≠ b := by
    rintro rfl
    rw [eval_mul,at_self hb,zero_mul] at hn
    contradiction
  by_cases hc : b = c
  · subst c
    exact ⟨b,2,hb,hab,by rw [eval_mul,at_self hb,zero_mul],Or.inr rfl,
      PoleAt.pair hb (Ne.symm hab) (show L a^k*(L b*L b) = L b^2*L a^k by ring)⟩
  exact ⟨b,1,hb,hab,by rw [eval_mul,at_self hb,zero_mul],Or.inl rfl,
    PoleAt.triple hb (Ne.symm hab) hc (show L a^k*(L b*L c) = L b^1*(L a^k*L c^1) by ring)⟩

theorem two_places (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b)
    (hx : w.eval (place a) = 0) (hy : w.eval (place b) = 0) (hd : w.natDegree ≤ 1) :
    w = 0 := by
  have he : w = C (w.coeff 0)+C (w.coeff 1)*X := by
    simpa [Finset.sum_range_succ] using w.as_sum_range_C_mul_X_pow' (show w.natDegree < 2 by omega)
  rw [he,eval_add,eval_C,eval_mul,eval_C,eval_X,place] at hx hy
  field_simp at hx hy
  have h₀ : w.coeff 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hx-hy
  simp only [h₀,mul_zero,zero_mul] at hx
  rw [he,h₀,show w.coeff 1 = 0 by linear_combination -hx,map_zero,zero_mul,zero_add]

variable [CharP K 7]

theorem Response.two_source [IsAlgClosed K] (ha : a ≠ 0) (ht : t.coeff 0 = 1)
    (hd : t.natDegree ≤ 2) (hl : 1 ≤ t.natDegree) (hn : t.eval (place a) ≠ 0)
    (hk : k = 5 ∨ k = 6) (hr : Response 7 37 38 (L a^k*t) r s
      (secondDrive (L a^k*t) u v z) J) (hj : J ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) : J ≠ 0 := by
  obtain ⟨B,hB,dB⟩ := prefix_six (L a^k*t)
  have h₀ := unit_origin_mul (unit_origin_pow (linear_zero a) k) ht
  obtain ⟨b,m,hb,hab,htb,hm,hp⟩ := other_pole ht hd hl hn k
  have hm' : (m:K) ≠ 0 := char_ne _ (by omega)
  have he : PoleAt (L a^k*t) a k :=
    PoleAt.make ha rfl (LogRow.trivial t) (by omega) ((GD.radial_le t).trans (by omega)) hn
  intro hj₀
  have hy : B.eval (place b) = 0 := by
    by_contra hx
    exact hp.source hm' hr hj h₀ hB dB hx hj₀
  rcases hk with rfl|rfl
  · have hx : B.eval (place a) = 0 := by
      by_contra hv
      exact he.source (char_ne _ (by decide)) hr hj h₀ hB dB hv hj₀
    obtain ⟨w,hw⟩ := hB
    have hh : (L a^5*t).natDegree = 5+t.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ (linear_ne _)) (ne_zero ht),natDegree_pow,lin_nat ha,
        mul_one]
    have hw₀ : w ≠ 0 := by
      intro hz
      rw [hz,mul_zero,sub_eq_zero] at hw
      rw [hw] at hh
      omega
    apply hw₀
    apply two_places ha hb hab
    · have hx' := congrArg (eval (place a)) hw
      rw [eval_sub,eval_mul,eval_pow,at_self ha,zero_pow (by decide : 5 ≠ 0),zero_mul,
        hx,sub_zero,eval_mul,eval_pow,eval_X] at hx'
      exact (mul_eq_zero.mp hx'.symm).resolve_left (pow_ne_zero _ (place_ne ha))
    · have hy' := congrArg (eval (place b)) hw
      rw [eval_sub,eval_mul,htb,mul_zero,hy,sub_zero,eval_mul,eval_pow,eval_X] at hy'
      exact (mul_eq_zero.mp hy'.symm).resolve_left (pow_ne_zero _ (place_ne hb))
    have hv := natDegree_sub_le (L a^5*t) B
    rw [hw,natDegree_mul (pow_ne_zero _ X_ne_zero) hw₀,natDegree_X_pow] at hv
    omega
  have hx : Agree 6 (B*L a) t := by
    apply (hB.symm.mul (Agree.refl _)).trans
    rw [show L a^6*t*L a = L a^7*t by ring]
    simpa only [one_mul] using (Mixed.low_mul _ (linear_zero a)).mul (Agree.refl t)
  obtain ⟨w,hw⟩ := hx
  have hw₀ : w.natDegree = 0 := by
    by_cases hz : w = 0
    · simp [hz]
    have hv : (B*L a-t).natDegree ≤ 6 := by unfold linear; compute_degree; omega
    rw [hw,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at hv
    omega
  rw [eq_C_of_natDegree_eq_zero hw₀] at hw
  have hy' := congrArg (eval (place b)) hw
  rw [eval_sub,eval_mul,hy,zero_mul,htb,sub_zero,eval_mul,eval_pow,eval_X,eval_C] at hy'
  rw [(mul_eq_zero.mp hy'.symm).resolve_left (pow_ne_zero _ (place_ne hb)),map_zero,
    mul_zero,sub_eq_zero] at hw
  exact hn (by rw [← hw,eval_mul,at_self ha,mul_zero])

end J2.ThreeNinetyOne.Eleven
