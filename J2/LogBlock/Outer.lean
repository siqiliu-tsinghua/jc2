module

public import J2.LogBlock.Order

/-! # Transport through two nested scales of an early separation -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}
variable {d x y z u v : O}

open Good

theorem Scale.forward (h : Scale ρ P Q) (hn : ρ ≠ 0) (hd : P.natDegree = n) :
    reflect n P = stretch ρ (reflect n Q) := by
  ext i
  rw [stretch_coeff,coeff_reflect,coeff_reflect,h.coeff hn,hd]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,Nat.sub_sub_self hi,mul_comm]
  have hh : Q.natDegree < revAt n i := by
    rw [h.size,hd,revAt_eq_self_of_lt (by omega)]
    omega
  rw [coeff_eq_zero_of_natDegree_lt hh,mul_zero,zero_mul]

theorem Gauge.outer (r : Gauge O n) (h : 5 ∣ ρ^m*d) (hm : 0 < m) (hi : i ≤ m)
    (hj : j*m ≤ n*i) (hd : d ∣ x) : r.π^j ∣ ρ^i*x := by
  apply power_dvd hm
  rw [← pow_mul,mul_pow,← pow_mul,Nat.mul_comm i m,pow_mul ρ]
  have hh := pow_dvd_pow_of_dvd h i
  rw [mul_pow,← r.step,← pow_mul] at hh
  exact (pow_dvd_pow r.π hj).trans (hh.trans (mul_dvd_mul (dvd_refl _)
    ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd hd m))))

theorem Gauge.inner (r : Gauge O n) (h : 5 ∣ ρ^m*d) (hm : 0 < m) (hi : i ≤ m)
    (hj : j*m ≤ n) (hd : LogBlock.Level (x^i) d) : r.π^j ∣ ρ*x := by
  apply r.bound _ hm hj
  rw [mul_pow]
  exact h.trans (mul_dvd_mul (dvd_refl _) (hd.rev.trans (pow_dvd_pow _ hi)))

theorem Zoom.order_dvd (z : Zoom e P Q (5*u) U) :
    5 ∣ z.ρ^height e P.natDegree Q.natDegree*z.d := by
  rw [← z.source]
  exact dvd_mul_right ..

theorem Zoom.source_ne (z : Zoom e P Q b U) (hb : b ≠ 0) : z.d ≠ 0 := by
  intro hz
  exact hb (z.source.trans (by rw [hz,mul_zero]))

theorem Zoom.inner_level {w : Zoom e P Q b U} (hw : red w.d ≠ 0) :
    Level (w.ρ^height e P.natDegree Q.natDegree) b := Level.of_unit hw w.source

theorem Scale.nested (h : Scale x P Q) (hn : x ≠ 0) (ha : a^j ∣ ρ*x)
    (hi : i ≤ j*(P.natDegree-m)) : a^i ∣ ρ^(P.natDegree-m)*P.coeff m := by
  rw [h.coeff hn,← mul_assoc,← mul_pow]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow a hi).trans
    (by rw [pow_mul];exact pow_dvd_pow_of_dvd ha _)) _

end J2.LogBlock
