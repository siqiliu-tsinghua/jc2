module

public import J2.ThreeNinetyOne.Eleven.LogRow

/-! # The first six coefficients determine the undifferentiated response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

theorem prefix_six (h : K[X]) : ∃ t, Agree 6 h t ∧ t.natDegree ≤ 5 := by
  let t := h %ₘ X^6
  have hx : (X:K[X])^6 ≠ 1 := by
    intro he
    have ht := congrArg natDegree he
    rw [natDegree_X_pow,natDegree_one] at ht
    contradiction
  refine ⟨t,⟨h /ₘ X^6,sub_eq_iff_eq_add'.mpr (modByMonic_add_div h (X^6)).symm⟩,?_⟩
  have hd := natDegree_modByMonic_lt h (monic_X_pow 6) hx
  rw [natDegree_X_pow] at hd
  exact Nat.le_of_lt_succ hd

variable [CharP K 7]

theorem Response.narrow (hr : Response 7 37 38 h r s T J) : r.natDegree ≤ 36 := by
  have hz : GD.radial r = 0 := by
    rw [hr.deriv,CharP.cast_eq_zero K[X] 7,zero_mul]
  have hd := hr.dr
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases le_or_gt i 38 with he|he
  · have ha := (CharP.cast_eq_zero_iff K 7 i).not.mpr (by omega)
    have hb := congrArg (fun a : K[X] => a.coeff i) hz
    rw [radial_coeff,coeff_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left ha
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)

theorem Response.prefix (hr : Response 7 37 38 h r s T J) (h₀ : h.coeff 0 = 1)
    (ht : Agree 6 h t) (dt : t.natDegree ≤ 5) :
    r = C (r.coeff 0)*t^7 := by
  have ha : Agree 37 (h^7) (t^7) := by
    have hh := pow_dvd_pow_of_dvd ht 7
    rw [sub_pow_char _ _ (p:=7),← pow_mul] at hh
    exact (pow_dvd_pow X (by decide : 37 ≤ 6*7)).trans hh
  have he := hr.low
  rw [h₀,one_pow,map_one,one_mul] at he
  exact short_eq (he.trans ((Agree.refl _).mul ha))
    (Nat.lt_succ_of_le hr.narrow)
    (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_pow]; omega))

/-- In the homogeneous case the five-degree prefix vanishes at each pole
of the logarithmic derivative. -/
theorem Response.pole (hr : Response 7 37 38 h r s (secondDrive h u v z) 0)
    (hn : r ≠ 0 ∨ s ≠ 0) (hh : LogRow h p q) (h₀ : h.coeff 0 = 1)
    (dp : p.natDegree ≤ 4) (dq : q.natDegree ≤ 4) (hp : p ≠ 0)
    (ht : Agree 6 h t) (dt : t.natDegree ≤ 5) {x : K} (hx : p.eval x = 0)
    (ha : q.eval x ≠ 0) : t.eval x = 0 := by
  have he := hr.clear hh h₀ dp dq
  rw [map_zero,zero_mul,zero_mul,mul_eq_zero,or_iff_right hp,sub_eq_zero] at he
  have hh' := hr.prefix h₀ ht dt
  have hc : r.coeff 0 ≠ 0 := by
    intro h'
    rw [h',map_zero,zero_mul] at hh'
    rw [hh',mul_zero] at he
    exact (hn.resolve_left (not_not.mpr hh')) ((mul_eq_zero.mp he).resolve_left hp)
  have hj := congrArg (eval x) he
  rw [eval_mul,hx,zero_mul,eval_mul,hh',eval_mul,eval_C,eval_pow,eq_comm] at hj
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left ha)).resolve_left hc)

omit [CharP K 7] in
theorem Response.moving_pole (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hj : J ≠ 0) (hh : LogRow h p q) (h₀ : h.coeff 0 = 1)
    (dp : p.natDegree ≤ 4) (dq : q.natDegree ≤ 4)
    {x : K} (hn : x ≠ 0) (hx : p.eval x = 0) (ha : q.eval x ≠ 0)
    (hb : q.eval x ≠ (GD.radial p).eval x) (he : (8:K) ≠ 0) :
    u+v*x = 0 := by
  have hv := congrArg (eval x) (hr.clear hh h₀ dp dq)
  rw [eval_mul,hx,zero_mul,eval_mul,eval_mul,eval_C,eval_pow,eval_X,eq_comm] at hv
  have ht := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hj (pow_ne_zero _ hn))
  simp only [forcing,numerator,slope,eval_mul,eval_add,eval_sub,eval_X,eval_C,
    eval_pow,eval_ofNat,hx,mul_zero,zero_mul,sub_zero,add_zero] at ht
  by_contra hv
  have hy := mul_ne_zero (mul_ne_zero (mul_ne_zero he hv) (mul_ne_zero he hv))
    (mul_ne_zero ha (sub_ne_zero.mpr hb))
  apply hy
  linear_combination ht

end J2.ThreeNinetyOne.Eleven
