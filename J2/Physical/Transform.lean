module

public import J2.Physical.Center

/-! # Four consecutive coefficients in the chart with symmetric reverse centres -/

@[expose] public section
noncomputable section
namespace J2.Physical
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q R A B T U V W : Plane K}
    {f g h l f' g' h' l' : Polynomial K} {a b d z J c : K} {m n r k i j : ℕ}

structure Four (P : Plane K) (f g h l : K[X]) : Prop where
  zero : border P = f
  one : coeffX P 1 = g
  two : coeffX P 2 = h
  three : coeffX P 3 = l

namespace Four
variable (p : Four P f g h l) (q : Four Q f' g' h' l')
include p

theorem add (q : Four Q f' g' h' l') :
    Four (P+Q) (f+f') (g+g') (h+h') (l+l') :=
  ⟨by rw [map_add,p.zero,q.zero],by rw [coeffX_add,p.one,q.one],
    by rw [coeffX_add,p.two,q.two],by rw [coeffX_add,p.three,q.three]⟩

theorem sub (q : Four Q f' g' h' l') :
    Four (P-Q) (f-f') (g-g') (h-h') (l-l') :=
  ⟨by rw [map_sub,p.zero,q.zero],by rw [coeffX_sub,p.one,q.one],
    by rw [coeffX_sub,p.two,q.two],by rw [coeffX_sub,p.three,q.three]⟩

theorem mul (q : Four Q f' g' h' l') :
    Four (P*Q) (f*f') (f*g'+g*f') (f*h'+g*g'+h*f') (f*l'+g*h'+h*g'+l*f') := by
  constructor
  · rw [map_mul,p.zero,q.zero]
  all_goals
    norm_num [coeffX_mul,Finset.sum_range_succ,p.zero,q.zero,p.one,q.one,p.two,q.two,p.three,q.three]

omit p in
theorem xrow : Four (x K) 0 1 0 0 := by
  have ht (i : ℕ) : coeffX (x K) i = if i = 1 then 1 else 0 := by
    simpa using coeffX_x_vertical (K := K) 1 1 i
  constructor <;> simp [ht]

omit p in
theorem vert (f : K[X]) : Four (vertical f) f 0 0 0 := by
  constructor <;> simp [coeffX_vertical]

omit p in
theorem yrow : Four (y K) X 0 0 0 := by simpa using vert (K := K) X

omit p in
theorem constant (c : K) : Four (MvPolynomial.C c) (C c) 0 0 0 := by
  simpa using vert (C c)

omit p in
theorem shift (c : K) : Four (shiftY 1 c) X (C c) 0 0 := by
  simpa [shiftY] using yrow.add ((constant c).mul xrow)

omit p in
theorem sixth (c : K) : Four (shiftY 1 c^6) (X^6) (6*C c*X^5) (15*C c^2*X^4) (20*C c^3*X^3) := by
  have h₂ := (shift c).mul (shift c)
  have hh := (h₂.mul h₂).mul h₂
  convert hh using 1 <;> ring

end Four

def middle (c : K) := subst (x K*shiftY 1 c) (y K^2-MvPolynomial.C c^2*x K^2)

theorem mid_x (c : K) : Four (middle c (x K)) 0 X (C c) 0 := by
  simpa [middle] using Four.xrow.mul (Four.shift c)

theorem mid_y (c : K) : Four (middle c (y K)) (X^2) 0 (-(C c)^2) 0 := by
  simpa [middle,sq] using (Four.yrow.mul Four.yrow).sub
    (((Four.constant c).mul (Four.constant c)).mul (Four.xrow.mul Four.xrow))

theorem four (P : Plane K) :
    Four P (border P) (coeffX P 1) (coeffX P 2) (coeffX P 3) := ⟨rfl,rfl,rfl,rfl⟩

theorem mid_rows (P : Plane K) (c : K) :
    Four (middle c P)
      (expand K 2 (border P))
      (X*expand K 2 (coeffX P 1))
      (X^2*expand K 2 (coeffX P 2)+C c*expand K 2 (coeffX P 1)-
        C c^2*expand K 2 (derivative (border P)))
      (X^3*expand K 2 (coeffX P 3)+2*C c*X*expand K 2 (coeffX P 2)-
        C c^2*X*expand K 2 (derivative (coeffX P 1))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hh := Four.constant a
    simpa [middle,hh.one,hh.two,hh.three] using hh
  | add P Q hp hq =>
    simp only [map_add,coeffX_add]
    convert hp.add hq using 1 <;> ring
  | mul_X P i ih =>
    fin_cases i
    · change Four (middle c (P*x K)) _ _ _ _
      have h := (four P).mul Four.xrow
      erw [map_mul,h.zero,h.one,h.two,h.three]
      simp only [map_zero,mul_zero,add_zero,zero_add,mul_one]
      convert ih.mul (mid_x c) using 1 <;> ring
    · change Four (middle c (P*y K)) _ _ _ _
      have h := (four P).mul Four.yrow
      erw [map_mul,h.zero,h.one,h.two,h.three]
      simp only [mul_zero,add_zero,zero_add,mul_one,derivative_mul,
        derivative_X,map_add,map_mul,expand_X]
      convert ih.mul (mid_y c) using 1 <;> ring

theorem Four.same (p : Four P f g h l) (q : Four Q f' g' h' l') (he : P = Q) :
    f = f' ∧ g = g' ∧ h = h' ∧ l = l' := by
  subst Q
  rw [← p.zero,← p.one,← p.two,← p.three,q.zero,q.one,q.two,q.three]
  simp

end J2.Physical
