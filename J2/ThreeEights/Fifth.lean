module

public import J2.Seven348.Triple.Marks

/-! # The two fifth powers over the reduced position cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEights
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- The position variable is the ratio b/(a-b) of the two nonzero centres. -/
def locus (t : K) := 7*t^6+21*t^5+15*t^4-5*t^3+15*t^2+21*t+7

theorem fifth [CharP K 17] (ht : locus t = 0) (hu : u^5 = t^6)
    (hv : (1+u)^5 = -(1+t)^6) : False := by
  let w := t*(1+t)
  let z := u*(1+u)
  have hp : 7*w^3-6*w^2+21*w+7 = 0 := by unfold w; exact (by unfold locus at ht; linear_combination ht)
  have hx : z^5+w^6 = 0 := by unfold z w; rw [mul_pow,mul_pow,hu,hv]; ring
  have hr : 5*z^2+5*z+2+6*w+9*w^2+2*w^3 = 0 := by
    unfold z w
    linear_combination hv-hu
  have h : (17:K) = 0 := CharP.cast_eq_zero K 17
  have hz : z^2+z+7*w^2 = 0 := by
    linear_combination 7*hr-2*hp-(2*z^2+2*z+4*w^2)*h
  let b := 4*w^2-5*w-7
  let c := w^2+w+6
  have he : z*b+c = 0 := by
    unfold b c
    linear_combination hx-(14*w^2+z^3-z^2+z*(1-7*w^2)-1)*hz +
      ((-7*w-6)*z-5*w^3+3*w^2-4)*hp +
      ((8*w^2+10*w+2)*z+2*w^6-3*w^5+13*w^4-3*w^2+5*w+2)*h
  have hf : c^2-c*b+7*w^2*b^2 = 0 := by
    linear_combination b^2*hz+(c-z*b-b)*he
  have hd : 3*w^2-5*w+1 = 0 := by
    unfold b c at hf
    linear_combination hf+(w^3+2*w^2+w+6)*hp +
      (-7*w^6+16*w^5+12*w^4-34*w^3-20*w^2-11*w-7)*h
  apply one_ne_zero (α := K)
  linear_combination (w^2-7*w-3)*hd+(2*w+3)*hp+(-w^4+w^3-3*w^2-5*w-1)*h


end J2.ThreeEights
