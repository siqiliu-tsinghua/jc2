module

public import J2.Octic.Model

/-! # Reading the triangular Jacobian equations of the octic -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

def p (h a b c d e : Polynomial K) : ℕ → Polynomial K
  | 0 => 256*a*h^2 + 64*b*h + 16*c + 256*h^4
  | 1 => 64*d*h + 16*e
  | 2 => 128*a*h + 16*b + 256*h^3
  | 3 => 16*d
  | 4 => 16*a + 96*h^2
  | 6 => 16*h
  | 8 => 1
  | _ => 0

theorem row (h a b c d e : Polynomial K) (i : ℕ) :
    slice (form h a b c d e) i = p h a b c d e i := by
  have he : form h a b c d e = y K^8 +
      along (16*h)*y K^6 +
      along (16*a + 96*h^2)*y K^4 +
      along (16*d)*y K^3 +
      along (128*a*h + 16*b + 256*h^3)*y K^2 +
      along (64*d*h + 16*e)*y K^1 +
      along (256*a*h^2 + 64*b*h + 16*c + 256*h^4) := by
    simp only [form,tail,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [he]
  simp only [slice_add,slice_y_pow,slice_along_term,slice_along]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | i+9 => simp [p]

theorem bracket (h a b c d e : Polynomial K) (Q : Plane K) (i : ℕ) :
    slice (jac (form h a b c d e) Q) i =
      ∑ j ∈ Finset.range (i+1),
        (derivative (p h a b c d e j) * ((↑(i-j:ℕ)+1:Polynomial K)*slice Q (i-j+1)) -
        ((j+1:Polynomial K)*p h a b c d e (j+1))*derivative (slice Q (i-j))) := by
  simp only [jac,slice_sub,slice_mul,slice_dx,slice_dy,row,Finset.sum_sub_distrib]

theorem Model.zero (g : Model Q h a b c d e J) (i : ℕ) (hi : 2 < i) :
    ∑ j ∈ Finset.range (i+1),
      (derivative (p h a b c d e j) * ((↑(i-j:ℕ)+1:Polynomial K)*slice Q (i-j+1)) -
       ((j+1:Polynomial K)*p h a b c d e (j+1))*derivative (slice Q (i-j))) = 0 := by
  rw [← bracket,g.source.1.slice_zero (by omega)]

theorem Model.high (g : Model Q h a b c d e J) (i : ℕ) (hi : 10 < i) : slice Q i = 0 :=
  g.right.bound.slice_zero (by omega)

end J2.Octic
