module

public import J2.ElevenAdic.Index

/-! # Unit changes of coordinates in the integral differential system -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S]
    {f g p N Z W : R[X]} {c d a b : R} {i j k m n : ℕ}

theorem var_stretch (a : R) : stretch a X = C a*X := X_comp
theorem const_stretch (a v : R) : stretch a (C v) = C v := C_comp
theorem deriv_stretch (a : R) (p : R[X]) :
    derivative (stretch a p) = C a * stretch a (derivative p) := by
  change derivative (p.comp _) = C a * (derivative p).comp _
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one]

theorem top_stretch (a : R) (f : R[X]) : top (stretch a f) = stretch a (top f) := by
  simp only [top,map_sub,map_mul,map_ofNat,var_stretch,deriv_stretch]
  ring

theorem bracket_stretch (a v : R) (f g : R[X]) (m n : ℕ) :
    bracket m n (stretch a f) (C v*stretch a g) = C v * stretch a (bracket m n f g) := by
  simp only [bracket,map_sub,map_mul,map_natCast,var_stretch,deriv_stretch,derivative_C_mul]
  ring

theorem tune (h : System f p N Z W c d) (a v : R) :
    System (stretch a f) (C (v*a^25)*stretch a p) (C v*stretch a N)
      (C (v^2*a^50)*stretch a Z) (C (v^2*a^25)*stretch a W)
      (v*a^26*c) (v^2*a^51*d) := by
  refine ⟨by simp [stretch_coeff,h.f0],(stretch_degree ..).trans h.df,
    (natDegree_C_mul_le ..).trans ((stretch_degree ..).trans h.dp),
    (natDegree_C_mul_le ..).trans ((stretch_degree ..).trans h.dn),
    (natDegree_C_mul_le ..).trans ((stretch_degree ..).trans h.dz),
    (natDegree_C_mul_le ..).trans ((stretch_degree ..).trans h.dw),?_,?_,?_⟩
  · have he := congrArg (stretch a) h.first
    simp only [map_neg,map_pow,map_mul,map_ofNat,var_stretch,mul_pow] at he
    rw [bracket_stretch,map_mul,map_pow]
    linear_combination C v*he
  · have he := congrArg (stretch a) h.center
    simp only [right,map_add,map_mul,map_pow,map_ofNat,var_stretch,const_stretch,mul_pow] at he
    simp only [right,top_stretch,map_mul,map_pow]
    linear_combination C v^2*C a^25*he
  · have he := agree_stretch h.low a
    rw [map_zero,Agree,sub_zero] at he
    rw [Agree,sub_zero]
    convert dvd_mul_of_dvd_right he (C (v^2*a^50)) using 1
    rw [obstruction,top_stretch,bracket_stretch]
    simp only [obstruction,map_add,map_pow,map_mul,map_sub,map_ofNat,
      var_stretch,const_stretch]
    ring

end J2.ElevenAdic
