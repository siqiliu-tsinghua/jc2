module

public import J2.Sixfold.Last.Reverse

/-! # A polynomial probe at the other end of the chart

Take T = U/X², z = X² L - t. The quadratic term in the
change of variables is absorbed into U. A single translation
of the last free coefficient in L gives V(0,Y) = Y.
-/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open MvPolynomial TwoRoots Cover OneForty Residue

variable {K : Type*} [Field K] {P Q U V L : Plane K} {a t u c d J r : K} {e : ℕ}

def tail (a t u c d : K) := d-c*(β a u + (a^2)⁻¹*t^2)

structure Test (k : ℕ) (a t u c d r : K) (U V L : Plane K) : Prop where
  unit : border U = 1
  linear : border V = Polynomial.X
  next : L = C c + x K^2*C d + x K^4*(y K - C r)
  height : U + x K^2*(C (β a u)+C (a^2)⁻¹*(x K^2*L-C t)^2) = 1
  width : x K^4*V = U^k*(L*U^2-C c*U-C (tail a t u c d)*x K^2)

private theorem cancellation (x y c d b D : Plane K) :
    let H := b+x^2*D
    let U := 1-x^2*H
    (c+x^2*d+x^4*y)*U^2-c*U-(d-c*b)*x^2 =
      x^4*(c*(H^2-D)-d*H*(U+1)+y*U^2) := by
  dsimp
  ring

theorem prepare (a t u c d : K) (k : ℕ := 3) : ∃ (r : K) (U V L : Plane K), Test k a t u c d r U V L := by
  let A := (a^2)⁻¹
  let B := β a u+A*t^2
  let r := c*(B^2+2*A*t*c)-2*d*B
  let L := C c + x K^2*C d + x K^4*(y K - C r)
  let D := C A*L*(x K^2*L-2*C t)
  let H := C B + x K^2*D
  let U := 1-x K^2*H
  let W := C c*(H^2-D)-C d*H*(U+1)+(y K-C r)*U^2
  refine ⟨r,U,U^k*W,L,?_,?_,rfl,?_,?_⟩
  · simp [U]
  · simp only [U,W,H,D,L,r,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,border_y,border_x,
      border_C]
    ring
  · simp only [U,H,D,B,A,map_add,map_mul,map_pow]
    ring
  · have ht : C (tail a t u c d) = (C d-C c*C B : Plane K) := by
      change C (d-c*B) = _
      rw [map_sub,map_mul]
    have hl : L*U^2-C c*U-C (tail a t u c d)*x K^2 = x K^4*W := by
      rw [ht]
      exact cancellation (x K) (y K-C r) (C c) (C d) (C B) D
    rw [hl]
    exact mul_left_comm _ _ _

namespace Test

variable {k : ℕ}

theorem un (h : Test k a t u c d r U V L) : U ≠ 0 := by
  intro he
  have := h.unit
  simp [he] at this

theorem ln (h : Test k a t u c d r U V L) : L ≠ 0 := by
  intro he
  rw [h.next] at he
  have hd := congrArg (pderiv 1) he
  simp [x,y] at hd

theorem cover (h : Test k a t u c d r U V L) (hp : RegularAt P e c d) :
    ∃ S : Plane K, subst (x K) (x K^3*L) P = x K^e*S := by
  obtain ⟨S,hS⟩ : x K^e ∣ zoom 7 1 (adjust c d P) :=
    ⟨_,zoom_eq hp⟩
  refine ⟨subst (x K) (y K-C r) S,?_⟩
  have hh := congrArg (subst (x K) (y K-C r)) hS
  rw [map_mul,map_pow,subst_x] at hh
  rw [← hh]
  simp only [zoom,adjust,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,
    pow_one,h.next]
  congr 2
  ring

end Test
end J2.Sixfold.Last
