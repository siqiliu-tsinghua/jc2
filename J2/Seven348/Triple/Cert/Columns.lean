module

public import J2.Seven348.Triple.Cert.Modulo

/-! # Reading three coefficients in each of the four columns -/

@[expose] public section
namespace J2.Seven348.Triple.Cert
open Polynomial Check.Packed

open Series Cell

variable {K : Type*} [Field K] {x t z y a d b c : K}
    {A D B F : K[X]} {r s u : Row}

theorem coeff_first (x t z y : K) (i j k : ℕ) :
    (value x t z y [i,j,k]).coeff 0 = denote x t z y i := by simp [value]

theorem coeff_middle (x t z y : K) (i j k : ℕ) :
    (value x t z y [i,j,k]).coeff 1 = denote x t z y j := by
  simp [value,coeff_add,coeff_X_mul,coeff_C]

theorem coeff_last (x t z y : K) (i j k : ℕ) :
    (value x t z y [i,j,k]).coeff 2 = denote x t z y k := by
  simp [value,coeff_add,coeff_X_mul,coeff_C]

theorem clock_values [CharP K 17] (h : cubic x t z ∣ derivative (cubic x t z)*square y^5-1) :
    denote x t z y r0.a = 0 ∧ denote x t z y r3.a = 0 ∧ denote x t z y r6.a = 0 := by
  have he := (reduce (clock_ok x t z y) (by decide : constantRows.length ≤ 3) clock_check).2
  rw [constantRows,(modByMonic_eq_zero_iff_dvd (cubic_data x t z).1).mpr h] at he
  exact ⟨by rw [← coeff_first _ _ _ _ _ r3.a r6.a,← he,coeff_zero],
    by rw [← coeff_middle _ _ _ _ r0.a _ r6.a,← he,coeff_zero],
    by rw [← coeff_last _ _ _ _ r0.a r3.a,← he,coeff_zero]⟩

theorem column_values
    (ha : A %ₘ cubic x t z = value x t z y [r.a,s.a,u.a])
    (hd : D %ₘ cubic x t z = value x t z y [r.d,s.d,u.d])
    (hb : B %ₘ cubic x t z = value x t z y [r.b,s.b,u.b])
    (hc : F %ₘ cubic x t z = value x t z y [r.c,s.c,u.c])
    (h : cubic x t z ∣ C a*A+C d*D+C b*B+C c*F) :
    Sat x t z y a d b c r ∧ Sat x t z y a d b c s ∧ Sat x t z y a d b c u := by
  have he := (modByMonic_eq_zero_iff_dvd (cubic_data x t z).1).mpr h
  simp only [add_modByMonic,← smul_eq_C_mul,smul_modByMonic,ha,hd,hb,hc] at he
  have hw (i : ℕ) := congrArg (fun f : K[X] => f.coeff i) he
  refine ⟨?_,?_,?_⟩
  · simpa only [Sat,coeff_add,coeff_smul,smul_eq_mul,coeff_first,coeff_zero,mul_comm] using hw 0
  · simpa only [Sat,coeff_add,coeff_smul,smul_eq_mul,coeff_middle,coeff_zero,mul_comm] using hw 1
  simpa only [Sat,coeff_add,coeff_smul,smul_eq_mul,coeff_last,coeff_zero,mul_comm] using hw 2

end J2.Seven348.Triple.Cert
