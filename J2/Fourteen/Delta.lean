module

public import J2.Fourteen.Mark
public import J2.GD.Jet.Agree
public import J2.Good.Newton

/-! # The coefficient at fifteen before dividing out the first factor of five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good GD

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

def cross (U V : R[X]) : R[X] := U^4*V+2*U^3*V^2+2*U^2*V^3+U*V^4

theorem cross_map {S : Type*} [CommRing S] (φ : R →+* S) (U V : R[X]) :
    (cross U V).map φ = cross (U.map φ) (V.map φ) := by
  simp [cross]

theorem cross_agree {U V W : R[X]} (h : Agree n V W) :
    Agree n (cross U V) (cross U W) := by
  exact ((((Agree.refl _).mul h).add ((Agree.refl _).mul (h.pow 2))).add
    ((Agree.refl _).mul (h.pow 3))).add ((Agree.refl _).mul (h.pow 4))

theorem delta [Nontrivial R] (W : R[X]) :
    ∃ U : R[X], U.natDegree ≤ 3 ∧ Agree 4 W U ∧
      (W^5).coeff 15 = W.coeff 3 ^ 5 + 5*(cross U (W-U)).coeff 15 := by
  let U := W %ₘ X^4
  have hu : U.natDegree ≤ 3 := by
    have hd := natDegree_modByMonic_lt W (monic_X_pow 4) (by
      intro he
      simpa using congrArg natDegree he)
    rw [natDegree_X_pow] at hd
    exact Nat.le_of_lt_succ hd
  have hv : Agree 4 W U := by
    refine ⟨W /ₘ X^4,?_⟩
    rw [sub_eq_iff_eq_add',modByMonic_add_div]
  have hz : X^20 ∣ (W-U)^5 := by
    rw [show 20 = 4*5 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd hv _
  have he : W^5 = U^5+5*cross U (W-U)+(W-U)^5 := by unfold cross; ring
  refine ⟨U,hu,hv,?_⟩
  rw [he,coeff_add,coeff_add,show (5:R[X]) = C 5 by rw [map_ofNat],coeff_C_mul,
    X_pow_dvd_iff.mp hz 15 (by decide),add_zero,hv.coeff (i := 3) (by decide)]
  rw [show (U^5).coeff 15 = U.coeff 3 ^ 5 from coeff_pow_of_natDegree_le hu]

def tail5 (a b c : K) : K[X] := C a*X^5+C b*X^10+C c*X^15

theorem tail_dvd (a b c : K) : X^5 ∣ tail5 a b c :=
  ⟨C a+C b*X^5+C c*X^10,by unfold tail5; ring⟩

theorem coeff_cross (g : K[X]) (a b c : K) :
    (cross g (g*tail5 a b c)).coeff 15 = a*(g^5).coeff 10+(b+2*a^2)*(g^5).coeff 5+
      (c+4*a*b+2*a^3)*(g^5).coeff 0 := by
  let Y := tail5 a b c
  have hv : Agree 16 (Y^2) (C (a^2)*X^10+C (2*a*b)*X^15) := by
    refine ⟨X^4*((C b)^2+2*C a*C c+2*C b*C c*X^5+(C c)^2*X^10),?_⟩
    simp only [Y,tail5,map_pow,map_mul,map_ofNat]; ring
  have hw : Agree 16 (Y^3) (C (a^3)*X^15) := by
    rw [pow_succ]
    refine (hv.mul (.refl _)).trans ⟨X^4*((C a)^2*(C b+C c*X^5)+2*C a*C b*
      (C a+C b*X^5+C c*X^10)),?_⟩
    simp only [Y,tail5,map_pow,map_mul,map_ofNat]; ring
  have hz : Agree 16 (Y^4) 0 := by
    rw [Agree,sub_zero]
    apply (pow_dvd_pow X (by decide : 16 ≤ 5*4)).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (tail_dvd a b c) _
  have he : cross g (g*Y) = (Y+2*Y^2+2*Y^3+Y^4)*g^5 := by unfold cross; ring
  have hu := ((((Agree.refl Y).add ((Agree.refl 2).mul hv)).add
    ((Agree.refl 2).mul hw)).add hz).mul (.refl (g^5))
  rw [he,hu.coeff (i := 15) (by decide),show Y + 2*(C (a^2)*X^10+C (2*a*b)*X^15) +
    2*(C (a^3)*X^15) + 0 = tail5 a (b+2*a^2) (c+4*a*b+2*a^3) by
      simp only [Y,tail5,map_pow,map_add,map_mul,map_ofNat]; ring]
  simp only [tail5,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
  norm_num

variable [CharP K 5]

theorem compare_root {w : K[X]} (hw : w.eval 0 = 1) (h : Agree 16 (w^4) f)
    (hg : g.eval 0 = 1) (he : Agree 16 (g*(1+tail5 a b c)*f) (g^5)) :
    Agree 16 w (g*(1+tail5 a b c)) := by
  let p := g*(1+tail5 a b c)
  have hp : p.eval 0 = 1 := by simp [p,tail5,hg]
  have hv : Agree 16 (p^5) (g^5) := by
    dsimp [p]
    rw [Agree,mul_pow,add_pow_char _ _ 5,one_pow,mul_add,mul_one,add_sub_cancel_left]
    apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow X (by decide : 16 ≤ 5*5)).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (tail_dvd a b c) _
  have hh : Agree 16 (p^4) f := by
    apply (xpow_cancel (show p.eval 0 ≠ 0 by rw [hp]; exact one_ne_zero)).mp
    rw [mul_sub,← pow_succ']
    exact hv.trans he.symm
  obtain ⟨u,hu,ht⟩ := power_diff hw hp 4
  have hn : u.eval 0 ≠ 0 := by
    rw [hu]
    exact natCast_nonzero (K := K) (p := 5) (by decide : 0 < 4) (by decide)
  change Agree 16 w p
  apply (xpow_cancel hn).mp
  rw [← show w^4-p^4 = u*(w-p) from ht]
  exact h.trans hh.symm

theorem read_tail {w U : K[X]} (hw : w.eval 0 = 1) (h : Agree 16 (w^4) f)
    (hu : U.natDegree ≤ 3) (hu' : Agree 4 w U)
    (hg : g.eval 0 = 1) (hd : g.natDegree ≤ 3)
    (he : Agree 16 (g*(1+tail5 a b c)*f) (g^5)) :
    w.coeff 5 = a ∧ (cross U (w-U)).coeff 15 =
      a*(g^5).coeff 10+(b+2*a^2)*(g^5).coeff 5+(c+4*a*b+2*a^3)*(g^5).coeff 0 := by
  have ht := compare_root hw h hg he
  rw [mul_add,mul_one] at ht
  have hh : Agree 4 w g := (ht.lower (by decide)).trans (by
    rw [Agree,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow X (by decide : 4 ≤ 5)).trans (tail_dvd a b c)) _)
  have heq : U = g := by
    ext i
    by_cases hi : i < 4
    · exact (hu'.symm.trans hh).coeff hi
    rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
  subst U
  constructor
  · rw [ht.coeff (by decide),coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide)),
      zero_add,mul_comm]
    simp only [tail5,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']
    norm_num [coeff_zero_eq_eval_zero,hg]
  have hs := ht.sub (Agree.refl g)
  rw [add_sub_cancel_left] at hs
  rw [(cross_agree (U := g) hs).coeff (by decide),coeff_cross]

end J2.Fourteen
