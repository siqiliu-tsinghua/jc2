module

public import J2.SevenTen.Root

/-! # The truncated eleventh power is the first polynomial generator -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

def low (n : ℕ) (p : K[X]) := p - Formal.high n p

theorem high_dvd (n : ℕ) (p : K[X]) : X^n ∣ Formal.high n p := by
  exact X_pow_dvd_iff.mpr fun i hi => by rw [Formal.coeff_high,ite_eq_left hi]

theorem low_agree (n : ℕ) (p : K[X]) : Agree n (low n p) p := by
  exact Agree.of_coeff fun i hi => by rw [low,coeff_sub,Formal.coeff_high,ite_eq_left hi,sub_zero]

theorem low_degree (n : ℕ) (p : K[X]) : (low (n+1) p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [low,coeff_sub,Formal.coeff_high,ite_eq_right (by omega),sub_self]

theorem first_order (k : K[X]) : X^16 ∣ Formal.first k := by
  have hh := high_dvd 16 (k^11)
  unfold Formal.first Formal.mix
  apply dvd_add
  · apply dvd_add <;> apply dvd_mul_of_dvd_right
    · exact dvd_mul_of_dvd_left hh _
    exact dvd_mul_of_dvd_left (radial_dvd hh) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh _) _

theorem first_formula (a : K) (k : K[X]) :
    u (C a*low 16 (k^11)) k = C a*Formal.first k := by
  simp only [u,flow,low,Formal.first,Formal.mix,axisY,GD.radial,derivative_C_mul,
    map_sub,derivative_pow,map_natCast,map_intCast]
  push_cast
  ring

theorem first_gen [CharZero K] (hk : k.eval 0 = 1) (hd : H.natDegree ≤ 15)
    (hu : X^16 ∣ u H k) :
    ∃ a : K, H = C a*low 16 (k^11) ∧ u H k = C a*Formal.first k := by
  let a := H.eval 0
  have hz : (H-C a*k^11).eval 0 = 0 := by simp [hk,a]
  have ht : X^16 ∣ GD.theta 11 1 k H := by
    apply (xpow_cancel (f := (-7:K[X])) (by norm_num)).mp
    change X^16 ∣ flow 11 1 (10*1) (10*11) H k at hu
    rwa [theta_flow] at hu
  have hs : Agree 16 H (C a*k^11) := by
    apply (theta_dvd_iff (m := 11) hk hz (by decide : 0 < 1)).mp
    rw [theta_sub,theta_scale,show GD.theta 11 1 k (k^11) = 0 by
      rw [theta_eq,derivative_pow,C_eq_natCast]
      norm_num
      ring,mul_zero,sub_zero]
    exact ht
  have he : H = C a*low 16 (k^11) :=
    eq_of_low_congr hd ((natDegree_C_mul_le ..).trans (low_degree ..))
      (hs.trans ((Agree.refl _).mul (low_agree 16 _).symm))
  exact ⟨a,he,by rw [he,first_formula]⟩

theorem second_order (f k : K[X]) : X^32 ∣ Formal.second f k := by
  have hd : X^32 ∣ Formal.part f k := high_dvd ..
  have hp := high_dvd 16 (k^11)
  have hu := first_order k
  unfold Formal.second Formal.mix
  apply dvd_add
  · refine dvd_add (dvd_add (dvd_mul_of_dvd_right (xpow_mul hp hu (by decide)) _)
      (dvd_mul_of_dvd_right (xpow_mul (radial_dvd hp) hu (by decide)) _))
      (dvd_mul_of_dvd_right (xpow_mul hp (radial_dvd hu) (by decide)) _)
  refine dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (radial_dvd hd) _) _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)

end J2.SevenTen.Grid
