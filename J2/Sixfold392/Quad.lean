module

public import J2.Sixfold392.Layer

/-! # A monic quadratic through the two cubic translations -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def phi (a b c : K) := C a+C b*x K+C c*x K^2

def quad (a b c d t : K) : Plane K :=
  y K^2 - phi a b c*y K - C (a*d)*x K^3 + C t*x K^4

def test (a b c d w : K) := quad a b c d 0 + x K^3*(C (d-w)*y K)

@[simp] theorem quad_border : border (quad a b c d t) =
    Polynomial.X*(Polynomial.X-Polynomial.C a) := by
  simp [quad,phi]
  ring

theorem quad_high : Bound (dir 1 2) (quad a b c d t) 4 := by
  have hx := bound_x K (dir 1 2)
  have hy := bound_y K (dir 1 2)
  have hp : Bound (dir 1 2) (phi a b c) 2 :=
    (((bound_C _ _).mono (by decide)).add ((hx.C_mul _).mono (by decide))).add
      (((hx.pow 2).C_mul _).mono (by decide))
  exact ((((hy.pow 2).mono (by decide)).sub ((hp.mul hy).mono (by decide))).sub
    (((hx.pow 3).C_mul _).mono (by decide))).add (((hx.pow 4).C_mul _).mono (by decide))

theorem loose (h : Bound (dir 1 2) P (↑(2*(2*e):ℕ))) :
    Bound (dir 1 3) P (↑(3*(2*e):ℕ)) := by
  intro m hm
  have hh := h _ hm
  rw [wt_dir] at hh ⊢
  omega

theorem test_high : Bound (dir 1 3) (test a b c d w) 6 :=
  (loose (e := 1) quad_high).add
    ((((bound_x _ _).pow 3).mul ((bound_y _ _).C_mul _)).mono (by decide))

private theorem inner (P : Plane K) : Bound (inward 19 5) P 0 ∧ Bound (inward 19 6) P 0 := by
  constructor <;> intro m _ <;> rw [wt_inward] <;> omega

theorem through : Wedge (quad a b c d t + x K^3*(C (d-w)*y K)) 1 d a b c w := by
  let A := y K + C d*x K^3
  let B := y K - phi a b c - C w*x K^3
  let F := C t + C d*(C b+C c*x K+C w*x K^2)
  rw [show quad a b c d t + x K^3*(C (d-w)*y K) = A*B+x K^4*F by
    simp only [A,B,F,quad,phi,map_mul,map_sub]; ring]
  constructor
  · have ha : south d A = y K := by simp [south,A]
    rw [map_add,map_mul,ha,map_mul,map_pow,show south d (x K) = x K by simp [south]]
    exact (((bound_y _ _).mul (inner _).1).mono (by decide)).add
      ((((bound_x _ _).pow 4).mul (inner _).1).mono (by decide))
  · have hb : stem a b c w B = y K := by simp [B,stem,bend,center,phi]; ring
    have hx : stem a b c w (x K) = x K := by simp [stem,bend,center]
    simp only [stem,map_add,map_mul,map_pow]
    unfold stem at hb hx
    rw [hb,hx]
    exact (((inner _).2.mul (bound_y _ _)).mono (by decide)).add
      ((((bound_x _ _).pow 4).mul (inner _).2).mono (by decide))

theorem quad_wedge : Wedge (quad a b c d t) 1 d a b c d := by
  simpa using (through (a := a) (b := b) (c := c) (d := d) (w := d) (t := t))


end J2.Sixfold392
