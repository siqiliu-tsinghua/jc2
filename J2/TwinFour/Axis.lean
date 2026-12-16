module

public import J2.Quintic.Shift

/-! # Leading coefficients with respect to the first variable -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

/-- A horizontal bound with the last coefficient, possibly zero. -/
structure Head (P : Plane K) (n : ℕ) (f : K[X]) : Prop where
  bound : Bound (axis 0) P n
  row : coeffX P n = f

namespace Head

theorem self (h : Bound (axis 0) P n) : Head P n (coeffX P n) := ⟨h,rfl⟩

theorem lower (h : Bound (axis 0) P i) (hi : i < n) : Head P n 0 :=
  ⟨h.mono (by omega),h.coeffX_zero (by omega)⟩

theorem add (hp : Head P n f) (hq : Head Q n g) : Head (P+Q) n (f+g) :=
  ⟨hp.bound.add hq.bound,by rw [coeffX_add,hp.row,hq.row]⟩

theorem sub (hp : Head P n f) (hq : Head Q n g) : Head (P-Q) n (f-g) :=
  ⟨hp.bound.sub hq.bound,by rw [coeffX_sub,hp.row,hq.row]⟩

theorem mul (hp : Head P n f) (hq : Head Q m g) : Head (P*Q) (n+m) (f*g) := by
  refine ⟨(hp.bound.mul hq.bound).mono (by omega),?_⟩
  rw [coeffX_mul,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)),
    hp.row,Nat.add_sub_cancel_left,hq.row]
  intro i _ hi
  rcases lt_or_gt_of_ne hi with hl|hl
  · rw [hq.bound.coeffX_zero (by omega),mul_zero]
  rw [hp.bound.coeffX_zero (by omega),zero_mul]

theorem scalar (c : K) : Head (MvPolynomial.C c) 0 (C c) :=
  ⟨bound_C _ _,by rw [coeffX_zero,border_C]⟩

theorem horizontal : Head (x K) 1 (1:K[X]) := by
  have he := coeffX_x_vertical (1:K[X]) 1 1
  exact ⟨bound_x _ _,by simpa using he⟩

theorem dx (hp : Head P (n+1) f) :
    Head (MvPolynomial.pderiv 0 P) n ((n+1:K[X])*f) :=
  ⟨(hp.bound.partial 0).mono (by simp [axis]),by rw [coeffX_dx,hp.row]⟩

theorem dy (hp : Head P n f) : Head (MvPolynomial.pderiv 1 P) n (derivative f) :=
  ⟨(hp.bound.partial 1).mono (by simp [axis]),by rw [coeffX_dy,hp.row]⟩

theorem jac21 (hp : Head P 2 f) (hq : Head Q 1 g) :
    Head (jac P Q) 2 (2*f*derivative g-derivative f*g) := by
  have h := (hp.dx.mul hq.dy).sub (hp.dy.mul hq.dx)
  norm_num at h
  exact h

end Head

end J2.TwinFour
