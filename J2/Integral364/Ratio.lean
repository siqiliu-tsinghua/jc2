module

public import J2.Integral364.Samples

/-! # Opposite residues force a unit ratio -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

omit [CharZero K] in
theorem read_amp (hf : f = X*pair a b^3) (hz : z^2 = a) :
    amplitude f 3 z = 8*a^2*(a-b)^3 := by
  subst a
  have he : f = (X-C z)^3*(X*((X+C z)*(X^2-C b))^3) := by
    rw [hf,pair,map_pow]
    ring
  rw [amplitude_factor he]
  simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X]
  ring

theorem quotient (hb : b ≠ 0) (hab : a ≠ b) (hj : J ≠ 0)
    (he : u+v = 0) (hs : angleUnit ((8*a^2*(a-b)^3)^2*u^5/J))
    (ht : angleUnit ((8*b^2*(b-a)^3)^2*v^5/J)) : angleUnit (a/b) := by
  have hn : v ≠ 0 := by
    rintro rfl
    obtain ⟨R,hR⟩ := Good.over_prime K (by decide : Nat.Prime 19)
    obtain ⟨w,hw,hw'⟩ := ht R hR
    exact hw' (hw.of_eq_zero (by simp))
  have hd := hs.divide ht
  rw [show u = -v by linear_combination he,show
    (8*a^2*(a-b)^3)^2*(-v)^5/J/((8*b^2*(b-a)^3)^2*v^5/J) = -((a/b)^4) by
      have := sub_ne_zero.mpr hab.symm
      field_simp
      ring] at hd
  exact hd.fourth

end J2.Integral364
