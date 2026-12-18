module

public import J2.Seven360.Fourth.Diagonal.Mirror

/-! # Monic remainders and their top coefficients -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


def read (D P : K[X]) := (P %ₘ D).coeff (D.natDegree-1)

theorem mod_degree (hd : D.Monic) (hm : 0 < D.natDegree) (P : K[X]) :
    (P %ₘ D).natDegree < D.natDegree := by
  apply natDegree_modByMonic_lt _ hd
  intro e
  rw [e,natDegree_one] at hm
  contradiction

theorem mod_unique (hd : D.Monic) (hr : R.natDegree < D.natDegree) (hh : D ∣ P-R) :
    P %ₘ D = R := by
  obtain ⟨Q,hQ⟩ := hh
  exact (div_modByMonic_unique Q R hd ⟨by linear_combination -hQ,
    degree_lt_degree hr⟩).2

theorem mod_congr (hd : D.Monic) (hm : 0 < D.natDegree) (hh : D ∣ P-Q) :
    P %ₘ D = Q %ₘ D := by
  apply mod_unique hd (mod_degree hd hm _)
  rw [show P-Q %ₘ D = P-Q-(Q %ₘ D-Q) by ring]
  exact dvd_sub hh (dvd_modByMonic_sub ..)

theorem read_congr (hd : D.Monic) (hm : 0 < D.natDegree) (hh : D ∣ P-Q) :
    read D P = read D Q := by
  rw [read,read,mod_congr hd hm hh]

theorem read_zero (hd : D.Monic) (hh : D ∣ P) : read D P = 0 := by
  rw [read,(modByMonic_eq_zero_iff_dvd hd).mpr hh,coeff_zero]

theorem read_mul (hd : D.Monic) (hm : 0 < D.natDegree) (ha : A.Monic) (P : K[X]) :
    read (A*D) (A*P) = read D P := by
  have he := natDegree_mul ha.ne_zero hd.ne_zero
  have hl := mod_degree hd hm P
  have hh : (A*(P %ₘ D)).natDegree < (A*D).natDegree :=
    natDegree_mul_le.trans_lt (by rw [he];omega)
  have hy : A*D ∣ A*P-A*(P %ₘ D) := by
    rw [← mul_sub]
    exact mul_dvd_mul (dvd_refl _) (by rw [← neg_sub, dvd_neg]; exact dvd_modByMonic_sub ..)
  rw [read,read,mod_unique (ha.mul hd) hh hy,he,Nat.add_sub_assoc hm,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega : (P %ₘ D).natDegree ≤ D.natDegree-1),
    coeff_natDegree,ha.leadingCoeff,one_mul]

theorem read_step (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X]) :
    X*(P %ₘ D) = ((X*P) %ₘ D) + C (read D P)*D := by
  have h₁ := mod_degree hd (by omega) P
  let T := X*(P %ₘ D)-C (read D P)*D
  have ht : T.natDegree ≤ n+1 := by
    unfold T
    compute_degree;omega
  have hc : T.coeff (n+1) = 0 := by
    have hh : D.coeff (n+1) = 1 := by rw [← hm,coeff_natDegree,hd.leadingCoeff]
    unfold T
    rw [coeff_sub,coeff_X_mul,coeff_C_mul,hh,mul_one,read,hm,
      Nat.add_sub_cancel,sub_self]
  have h₂ : T.natDegree < D.natDegree := by
    rw [hm]
    by_contra! he
    have h₃ := le_antisymm ht he
    rw [← h₃,coeff_natDegree,leadingCoeff_eq_zero] at hc
    simp [hc] at h₃
  have hr : D ∣ X*P-T := by
    rw [show X*P-T = C (read D P)*D-X*(P %ₘ D-P) by unfold T;ring]
    exact dvd_sub (dvd_mul_left ..) (dvd_mul_of_dvd_right (dvd_modByMonic_sub ..) _)
  exact sub_eq_iff_eq_add.mp (mod_unique hd h₂ hr).symm

end Diagonal

end Fourth

end J2.Seven360
