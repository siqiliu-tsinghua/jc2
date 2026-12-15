module

public import J2.Fourteen.Powers

/-! # Reading the fourth coefficient from degree twenty -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good GD

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

theorem digit_bound [Nontrivial R] (W : R[X]) (k : ℕ) :
    ∃ U : R[X], U.natDegree ≤ k ∧ Agree (k+1) W U ∧
      (W^5).coeff (k*5) = W.coeff k ^ 5 + 5*(cross U (W-U)).coeff (k*5) := by
  let U := W %ₘ X^(k+1)
  have hu : U.natDegree ≤ k := by
    have hd := natDegree_modByMonic_lt W (monic_X_pow (k+1)) (by
      intro he
      simpa using congrArg natDegree he)
    rw [natDegree_X_pow] at hd
    exact Nat.le_of_lt_succ hd
  have hv : Agree (k+1) W U := by
    refine ⟨W /ₘ X^(k+1),?_⟩
    rw [sub_eq_iff_eq_add',modByMonic_add_div]
  have hz : X^((k+1)*5) ∣ (W-U)^5 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hv _
  have he : W^5 = U^5+5*cross U (W-U)+(W-U)^5 := by unfold cross; ring
  refine ⟨U,hu,hv,?_⟩
  rw [he,coeff_add,coeff_add,show (5:R[X]) = C 5 by rw [map_ofNat],coeff_C_mul,
    X_pow_dvd_iff.mp hz (k*5) (by omega),add_zero,hv.coeff (i := k) (by omega)]
  rw [Nat.mul_comm k,coeff_pow_of_natDegree_le hu]

def negative (R : Type*) [CommRing R] : R[X] := -X^5+X^10-X^15+X^20

theorem cross_negative (p : K[X]) : Agree 25 (cross p (p*negative K))
    ((-X^5+3*X^10-7*X^15+14*X^20)*p^5) := by
  refine ⟨(-24+36*X^5-48*X^10+57*X^15-60*X^20+56*X^25-46*X^30+33*X^35-
    20*X^40+10*X^45-4*X^50+X^55)*p^5,?_⟩
  unfold negative cross
  ring

theorem Stem.cross_at {P Y U : K[X]} (hs : Stem f g l) (hu : U.natDegree ≤ 4)
    (hw : Agree 5 l U) (hp : P.natDegree ≤ 4) (hy : X^5 ∣ Y)
    (he : Agree 25 (P*(1+Y)*f) g) :
    (cross U (l-U)).coeff 20 = (cross P (P*Y)).coeff 20 := by
  have hn : f.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero,hs.origins.1];exact one_ne_zero
  have ht : Agree 25 l (P*(1+Y)) := by
    apply (xpow_cancel hn).mp
    rw [mul_comm,sub_mul]
    have ha := (Agree.refl l).mul hs.fourth.symm
    rw [← pow_succ'] at ha
    exact (ha.trans hs.fifth).trans he.symm
  rw [mul_add,mul_one] at ht
  have hh : Agree 5 l P := (ht.lower (by decide)).trans (by
    rw [Agree,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hy _)
  have hU : U = P := by
    ext i
    by_cases hi : i < 5
    · exact (hw.symm.trans hh).coeff hi
    rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]
  subst U
  have hv := ht.sub (.refl P)
  rw [add_sub_cancel_left] at hv
  exact (cross_agree hv).coeff (by decide)

def ExactFourth (f : K[X]) :=
  f = sparse 1 0 ∨ f = (1+X)^4*bar 1 ∨ f = (1+X)^3*bar 0

theorem Stem.twenty [CharP K 5] {U : K[X]} (hs : Stem f g l) (hu : U.natDegree ≤ 4)
    (hw : Agree 5 l U) (hf : ExactFourth f) :
    (cross U (l-U)).coeff 20 ≠ 0 := by
  have hd : X^5 ∣ negative K := ⟨-1+X^5-X^10+X^15,by unfold negative;ring⟩
  have hb : (1+X:K[X])^5 = 1+X^5 := by rw [add_pow_char _ _ 5,one_pow]
  have h₂ : (2:K) ≠ 0 := by
    simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  rcases hf with rfl|rfl|rfl
  · rw [hs.cross_at (P:=1) hu hw (by simp) hd (by
      rw [hs.first.1]
      refine ⟨1,?_⟩
      simp only [sparse,map_one,map_zero,negative];ring),
      (cross_negative _).coeff (by decide)]
    norm_num [coeff_X_pow,coeff_mul_X_pow,coeff_neg,coeff_sub]
    intro h
    apply h₂
    linear_combination -2*h+6*five K
  · rw [hs.cross_at (P:=1+X) hu hw (by compute_degree!) hd (by
      rw [hs.second.1]
      refine ⟨1+X^5,?_⟩
      rw [show (1+X)*(1+negative K)*((1+X)^4*bar 1) = (1+X)^5*(1+negative K)*bar 1 by ring,hb]
      simp only [bar,map_one,negative];ring),
      (cross_negative _).coeff (by decide),hb]
    norm_num [mul_add,coeff_mul_X_pow',coeff_X_pow]
    intro h
    apply h₂
    linear_combination h-five K
  · rw [hs.cross_at (P:=(1+X)^2) hu hw (by compute_degree!) (dvd_refl (X^5)) (by
      rw [hs.third.1]
      refine ⟨0,?_⟩
      rw [show (1+X:K[X])^2*(1+X^5)*((1+X)^3*bar 0) = (1+X)^5*(1+X^5)*bar 0 by ring,hb]
      simp only [bar,map_one,map_zero]; ring)]
    rw [show cross ((1+X:K[X])^2) ((1+X)^2*X^5) =
      ((1+X)^5)^2*(X^5+2*X^10+2*X^15+X^20) by unfold cross;ring,hb]
    rw [show (1+(X:K[X])^5)^2*(X^5+2*X^10+2*X^15+X^20) =
      X^5+4*X^10+7*X^15+7*X^20+4*X^25+X^30 by ring]
    norm_num [coeff_X_pow,coeff_mul_X_pow]
    intro h
    apply h₂
    linear_combination h-five K

theorem Stem.fourth_depth [Nontrivial R] [CharP E 5] (φ : R →+* E)
    {F G W : R[X]} (h : Stem F G W) :
    ∃ d : R, (ExactFourth (F.map φ) → φ d ≠ 0) ∧ W.coeff 4 ^ 5 = 5*d := by
  obtain ⟨U,du,hu,he⟩ := digit_bound W 4
  rw [h.fifth.coeff (by decide),coeff_eq_zero_of_natDegree_lt (h.degree₂.trans_lt (by decide))] at he
  refine ⟨-(cross U (W-U)).coeff 20,?_,?_⟩
  · intro hf
    rw [map_neg,neg_ne_zero,← coeff_map,cross_map,Polynomial.map_sub]
    exact (h.map φ).twenty (natDegree_map_le.trans du) (hu.map φ) hf
  change 0 = W.coeff 4 ^ 5 + 5*(cross U (W-U)).coeff 20 at he
  linear_combination -he

end J2.Fourteen
