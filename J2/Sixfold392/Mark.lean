module

public import J2.Sixfold392.Pair

/-! # Pairwise Jacobians in powers of x, V and y -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Bin where
  i : ℕ
  j : ℕ
  o : ℕ
  deriving DecidableEq, Repr

def Bin.val (s : Bin) (V : Plane K) := x K^s.i*V^s.j*y K^s.o

def Cell.bin (s : Cell) : Bin := ⟨s.i,s.j,s.odd.toNat⟩

def Bin.join (s u : Bin) : Bin := ⟨s.i+u.i,s.j+u.j,s.o+u.o⟩

theorem Bin.val_join (s u : Bin) (V : Plane K) :
    (s.join u).val V = s.val V*u.val V := by simp only [join,val,pow_add]; ring

theorem Cell.val (s : Cell) (V : Plane K) : s.bin.val V = atom V s := by
  obtain ⟨i,j,(_|_)⟩ := s <;> simp [Cell.bin,Bin.val,atom,mul_comm]

def hor (V : Plane K) := -(x K*pderiv 0 V)

theorem Bin.rad (s : Bin) (E : ℤ) (V : Plane K) :
    V*radial E (s.val V) = s.val V*(((E:Plane K)-s.i)*V+s.j*hor V) := by
  rw [val,radial,hor,pderiv_mul,pderiv_mul,
    show pderiv 0 (y K^s.o) = 0 by simp [y]]
  have hx := scaled_diff_pow (x K) 0 s.i
  rw [show pderiv 0 (x K) = 1 by simp [x]] at hx
  linear_combination -V*V^s.j*y K^s.o*hx - x K^s.i*y K^s.o*x K*(scaled_diff_pow V 0 s.j)

theorem Bin.der (s : Bin) (V : Plane K) :
    (y K*V)*pderiv 1 (s.val V) = s.val V*(s.o*V+s.j*y K*pderiv 1 V) := by
  rw [val,pderiv_mul,pderiv_mul,show pderiv 1 (x K^s.i) = 0 by simp [x]]
  have hy := scaled_diff_pow (y K) 1 s.o
  rw [show pderiv 1 (y K) = 1 by simp [y]] at hy
  linear_combination V*x K^s.i*V^s.j*hy + x K^s.i*y K^s.o*y K*(scaled_diff_pow V 1 s.j)

structure Mark where
  pos : Bin
  D : ℤ
  A : ℤ
  B : ℤ
  deriving DecidableEq, Repr

def mark (E F : ℤ) (s u : Bin) : Mark :=
  ⟨s.join u,(E-s.i)*u.o-(F-u.i)*s.o,(E-s.i)*u.j-(F-u.i)*s.j,
    (s.j:ℤ)*u.o-(s.o:ℤ)*u.j⟩

def Mark.out (m : Mark) (V : Plane K) :=
  x K^m.pos.i*(m.D*V^m.pos.j*y K^(m.pos.o-1) +
    V^(m.pos.j-1)*(m.A*y K^m.pos.o*pderiv 1 V+m.B*y K^(m.pos.o-1)*hor V))


theorem Mark.shift (m : Mark) (V : Plane K)
    (ho : m.pos.o = 0 → m.D = 0 ∧ m.B = 0) (hj : m.pos.j = 0 → m.A = 0 ∧ m.B = 0) :
    V*(y K*V)*m.out V =
      m.pos.val V*(m.D*V^2+(m.A*y K*pderiv 1 V+m.B*hor V)*V) := by
  by_cases h : m.pos.j = 0
  · obtain ⟨ha,hb⟩ := hj h
    by_cases e : m.pos.o = 0
    · simp [out,Bin.val,ha,hb,(ho e).1]
    · have he := pow_sub_mul_pow (y K) (show 1 ≤ m.pos.o by omega)
      rw [pow_one] at he
      simp only [out,Bin.val,ha,hb,Int.cast_zero]
      linear_combination (m.D:Plane K)*x K^m.pos.i*V^m.pos.j*V^2*he
  have hv := pow_sub_mul_pow V (show 1 ≤ m.pos.j by omega)
  rw [pow_one] at hv
  by_cases e : m.pos.o = 0
  · obtain ⟨hd,hb⟩ := ho e
    simp only [out,Bin.val,hd,hb,Int.cast_zero]
    linear_combination x K^m.pos.i*V*m.A*y K^m.pos.o*y K*pderiv 1 V*hv
  have he := pow_sub_mul_pow (y K) (show 1 ≤ m.pos.o by omega)
  rw [pow_one] at he
  simp only [out,Bin.val]
  linear_combination x K^m.pos.i*(m.D*V^m.pos.j*V^2+V^(m.pos.j-1)*V^2*m.B*hor V)*he +
    x K^m.pos.i*V*(m.A*y K^m.pos.o*y K*pderiv 1 V+m.B*y K^m.pos.o*hor V)*hv

theorem jac_bin (E F : ℤ) (s u : Bin) (hv : V ≠ 0) :
    localJac E F (s.val V) (u.val V) = (mark E F s u).out V := by
  apply mul_left_cancel₀ (mul_ne_zero hv (mul_ne_zero
    (X_ne_zero (R := K) (1:Fin 2)) hv))
  rw [Mark.shift _ V (by simp [mark,Bin.join]; aesop) (by simp [mark,Bin.join]; aesop)]
  calc
    _ = V*radial E (s.val V) * (y K*V*pderiv 1 (u.val V)) -
        (y K*V*pderiv 1 (s.val V)) * (V*radial F (u.val V)) := by unfold localJac; ring
    _ = _ := by
      rw [Bin.rad,Bin.rad,Bin.der,Bin.der]
      simp only [mark,Bin.val_join,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
      ring

end J2.Sixfold392
