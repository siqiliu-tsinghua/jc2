module

public import J2.Mother26.Angle.NoCommon
public import J2.Good.Horner
public import J2.Good.Closed
public import J2.Good.JetReduction
public import J2.Good.Survival
public import J2.GD.Terminal

/-! # Specialization at 37 without losing the leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.Mother26.Angle
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {f g l s A B : Polynomial K} {x u L : K}

theorem last_degree [IsAlgClosed K] [CharP K 37] (h : Balance 3 2 27 f g l)
    (dg : g.natDegree ≤ 16) (dl : 27+l.natDegree ≤ 33)
    (hn : ¬ (f = 1 ∧ g = 1 ∧ l = 1))
    (hd : ∃ c, f^3-g^2 = l*(C c*X^27)) : l.natDegree = 6 := by
  obtain ⟨c,hc⟩ := hd
  have he : X^27 ∣ bracket 3 2 f g := by
    apply (xpow_cancel (f := l) (by rw [← coeff_zero_eq_eval_zero,h.l0]; exact one_ne_zero)).mp
    rw [mul_comm,← h.first,hc]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have hh : 27 ≤ f.natDegree+g.natDegree := by
    by_contra! hs
    exact hn (h.rigid (p := 37) (by decide) (by decide) (by omega) (by omega) he hs)
  have ha := natDegree_sub_eq_left_of_natDegree_lt
    (show (g^2).natDegree < (f^3).natDegree by rw [natDegree_pow,natDegree_pow]; omega)
  rw [hc,natDegree_pow] at ha
  have hb := natDegree_mul_le (p := l) (q := C c*X^27)
  have hd := natDegree_C_mul_le c (X^27)
  rw [natDegree_X_pow] at hd
  omega

theorem red_compatible (O : ValuationSubring K) : Compatible (Red O) :=
  ⟨Red.nat O,Red.add,Red.sub,Red.mul⟩

theorem exclude [CharZero K] [IsAlgClosed K] (h : Terminal 2 3 11 2 27 A B f g u L)
    (hs : Jet 1 2 12 f s) (ds : s.natDegree ≤ 11) (hx : Check.Horner.val x clock = 0)
    (hz : obstruction x (s.coeff 6) (s.coeff 7) (s.coeff 8)
      (s.coeff 9) (s.coeff 10) (s.coeff 11) = 0) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 37)
  let := closed_residue O
  have hu : Check.Horner.val (0 : ResidueField O) clock.reverse ≠ 0 := by
    norm_num [Check.Horner.val,clock]
    change (4096 : ResidueField O) ≠ 0
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 37]
    decide
  obtain ⟨y,hy,hy'⟩ := Check.Horner.reduce_root hx hu
  obtain ⟨c,hc,he⟩ := h.bracket
  have ha := theta_le 3 2 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at ha
  have df := h.small.low
  have dg := h.large.low
  obtain ⟨a,F,G,H,S,_,_,hr,hb,dF,dG,dH,hn,hd,h0,hq⟩ :=
    jet_reduction (n := 11) (by decide : 2 < 37) (residue O) (by decide : 0 < 3)
      (by decide : 0 < 2) (by decide : 0 < 27) h.small.base h.large.base hc he (by omega) hs ds
  have hm := hb.map (residue O)
  have hl := last_degree hm (by omega) (by omega) hn hd
  have hj : Jet 1 2 12 (F.map (residue O)) (S.map (residue O)) :=
    ⟨by decide,by rw [← coeff_zero_eq_eval_zero,hm.f0],
      by rw [← coeff_zero_eq_eval_zero,h0],by rw [pow_one]; exact hq⟩
  have ht : Reduced (F.map (residue O)) (G.map (residue O)) (H.map (residue O)) (S.map (residue O)) :=
    ⟨hm,hj,by omega,by omega,hl⟩
  have hr' (i : ℕ) : Red O (a^i*s.coeff i) ((S.map (residue O)).coeff i) := by
    refine ⟨S.coeff i,?_,(coeff_map ..).symm⟩
    change O.subtype (S.coeff i) = _
    rw [← coeff_map,hr,coeff_dilate,mul_comm]
  have ho := (red_compatible O).map hy (hr' 6) (hr' 7) (hr' 8) (hr' 9) (hr' 10) (hr' 11)
  rw [obstruction_scale,hz,mul_zero] at ho
  exact ht.exclude hy' (ho.of_eq_zero rfl)

end J2.Mother26.Angle
