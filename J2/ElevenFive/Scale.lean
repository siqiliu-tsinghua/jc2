module

public import J2.ElevenFive.Reverse

/-! # Coordinate and amplitude changes preserving the eight leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


variable {W : K[X]} {s : K}


theorem theta_change (m n : ℕ) (a u v : K) (f g : K[X]) :
    theta m n (C u*dilate a f) (C v*dilate a g) =
      C (u*v)*dilate a (theta m n f g) := by
  rw [← bracket_eq,← bracket_eq,← bracket_dilate]
  simp only [bracket,derivative_C_mul,map_mul]
  ring

theorem slope_change (a u : K) (f : K[X]) :
    slope (C u*dilate a f) = C u*dilate a (slope f) := by
  simp only [slope,GD.radial,map_sub,map_mul,map_ofNat,dilate_X,derivative_C_mul,
    derivative_dilate]
  ring

theorem balance_change (a u v : K) (f p Z : K[X]) (c d : K) :
    balance (C u*dilate a f) (C (u*v*a^25)*dilate a p) (C (u*v^2*a^50)*dilate a Z)
      (v*a^26*c) (v^2*a^51*d) = C (u^2*v^2*a^50)*dilate a (balance f p Z c d) := by
  rw [balance,phi,theta_change,slope_change,balance,phi]
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,dilate_X,dilate_C]
  ring

theorem Packet.change (h : Packet f p N Z W c d) (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Packet (C u*dilate a f) (C (u*v*a^25)*dilate a p)
      (C v*dilate a N) (C (u*v^2*a^50)*dilate a Z)
      (C (v^2*a^25)*dilate a W) (v*a^26*c) (v^2*a^51*d) := by
  refine ⟨scalar_le _ ((dilate_degree _ _).trans h.df),
    scalar_le _ ((dilate_degree _ _).trans h.dp),?_,
    scalar_le _ ((dilate_degree _ _).trans h.dn),scalar_le _ ((dilate_degree _ _).trans h.dz),
    scalar_le _ ((dilate_degree _ _).trans h.dw),?_,?_,?_⟩
  · rw [coeff_C_mul,coeff_dilate,pow_zero,mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ ha)) h.unit
  · rw [theta_change]
    have he := congrArg (dilate a) h.first
    simp only [map_neg,map_pow,map_mul,map_ofNat,dilate_X,mul_pow] at he
    simp only [map_mul,map_pow]
    linear_combination C u*C v*he
  · rw [slope_change]
    have he := congrArg (dilate a) h.center
    simp only [map_add,map_mul,map_pow,map_ofNat,dilate_X,dilate_C,mul_pow] at he
    simp only [map_mul,map_pow]
    linear_combination C u*C v^2*C a^25*he
  · rw [balance_change]
    apply dvd_mul_of_dvd_right
    have he := map_dvd (dilate a) h.low
    rw [map_pow,dilate_X,mul_pow] at he
    exact dvd_trans (dvd_mul_left _ _) he

theorem Packet.scale (h : Packet f p N Z W c d) (hu : u ≠ 0) (hv : v ≠ 0) :
    Packet (C u*f) (C (u*v)*p) (C v*N) (C (u*v^2)*Z) (C (v^2)*W) (v*c) (v^2*d) := by
  simpa [dilate] using h.change one_ne_zero hu hv

end J2.ElevenFive
