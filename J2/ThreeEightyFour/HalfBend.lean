module

public import J2.ThreeEightyFour.HalfSplit

/-! # Two homogeneous constraints on the normalized four coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g l A B U V T : K[X]} {a b c d u v : K}

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Weighted equations for the powers 12 through 15 of the square root.
The first pair of inputs will be a common multiple of u² and v. -/
def Bend (U V x y z t : R) : Prop :=
  let L := 11*U-6*V
  let M := 21*U-10*V
  x = 0 ∨
  L*x*z = M*y^2 ∧
  2*L^2*((45*U-16*V)*x^2*t-(182*U-32*V)*x*y*z+147*U*y^3) =
    U*(21*L-11*M)^2*y^3

namespace Bend

variable {u v x y z t : R}

theorem map (h : Bend u v x y z t) (φ : R →+* S) :
    Bend (φ u) (φ v) (φ x) (φ y) (φ z) (φ t) := by
  simp only [Bend] at h ⊢
  rcases h with h|⟨e,f⟩
  · exact .inl (by rw [h,map_zero])
  right
  simpa only [map_mul,map_pow,map_add,map_sub,map_ofNat] using
    And.intro (congrArg φ e) (congrArg φ f)

theorem pull (φ : R →+* S) (hi : Function.Injective φ)
    (h : Bend (φ u) (φ v) (φ x) (φ y) (φ z) (φ t)) : Bend u v x y z t := by
  simp only [Bend] at h ⊢
  rcases h with h|⟨e,f⟩
  · exact .inl (hi (by rw [map_zero,h]))
  right
  constructor <;> apply hi <;> simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,e,f]

theorem scale (h : Bend u v x y z t) (a b : R) :
    Bend (a*u) (a*v) (x*b^12) (y*b^13) (z*b^14) (t*b^15) := by
  simp only [Bend] at h ⊢
  rcases h with h|⟨e,f⟩
  · exact .inl (by rw [h,zero_mul])
  right
  constructor
  · linear_combination a*b^26*e
  linear_combination a^3*b^39*f

theorem reduced {E : Type*} [Field E] [CharP E 19] {u x y z t : E}
    (h : Bend u (6*u) x y z t) (hu : u ≠ 0) : Failure x y z t := by
  simp only [Bend] at h
  rcases h with h|⟨e,f⟩
  · exact .inl h
  right
  have h19 : (19:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 19
  have eq : x*z = 16*y^2 := by
    have hn : (6:E) ≠ 0 := by simpa using
      (natCast_nonzero (K := E) (by decide : 0 < 6) (by decide : 6 < 19))
    apply mul_left_cancel₀ (mul_ne_zero hn hu)
    linear_combination -e - u*(x*z+3*y^2)*h19
  refine ⟨eq,?_⟩
  have hn : (5:E) ≠ 0 := by simpa using
    (natCast_nonzero (K := E) (by decide : 0 < 5) (by decide : 5 < 19))
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 3 hu))
  linear_combination -f + 12500*u^3*y*eq + u^3*(-3355*x^2*t+19711*y^3)*h19

end Bend

end J2.ThreeEightyFour.Half
