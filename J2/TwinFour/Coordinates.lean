module

public import J2.TwinFour.Match
public import J2.TwinFour.Sheets

/-! # The common quadratic extension from the two matched affine coordinates -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

structure Atlas (K : Type*) [Field K] where
  z : K
  w : K
  l : K
  r : K
  a : K
  b : K
  t : K
  s : K
  sep : z ≠ w
  an : a ≠ 0
  bn : b ≠ 0
  shift : t+s = 0

namespace Atlas
variable (q : Atlas K)

def flip : Atlas K :=
  ⟨q.w,q.z,q.r,q.l,q.b,q.a,q.s,q.t,q.sep.symm,q.bn,q.an,(add_comm _ _).trans q.shift⟩

def gap := q.z-q.w
def off := q.l-q.r
def left := q.gap*q.a^2
def right := -q.gap*q.b^2
def drift := 2*q.gap*q.t

def u := linear q.l q.z
def v := linear q.r q.w
def Z := q.u*q.v
def H := q.Z^2-MvPolynomial.C q.drift*q.Z-MvPolynomial.C q.left*q.v-MvPolynomial.C q.right*q.u
def R := MvPolynomial.C q.right*q.u-MvPolynomial.C q.left*q.v

theorem gap_ne : q.gap ≠ 0 := sub_ne_zero.mpr q.sep
theorem left_ne : q.left ≠ 0 := mul_ne_zero q.gap_ne (pow_ne_zero _ q.an)
theorem right_ne : q.right ≠ 0 := mul_ne_zero (neg_ne_zero.mpr q.gap_ne) (pow_ne_zero _ q.bn)

@[simp] theorem flip_Z : q.flip.Z = q.Z := mul_comm q.v q.u
@[simp] theorem flip_left : q.flip.left = q.right := by
  change (q.w-q.z)*q.b^2 = -(q.z-q.w)*q.b^2
  rw [neg_sub]
@[simp] theorem flip_right : q.flip.right = q.left := by
  change -(q.w-q.z)*q.a^2 = (q.z-q.w)*q.a^2
  rw [neg_sub]
@[simp] theorem flip_drift : q.flip.drift = q.drift := by
  change 2*(q.w-q.z)*q.s = 2*(q.z-q.w)*q.t
  linear_combination 2*(q.w-q.z)*q.shift
@[simp] theorem flip_H : q.flip.H = q.H := by
  simp only [H,flip_Z,flip_drift,flip_left,flip_right]
  exact sub_right_comm _ _ _
@[simp] theorem flip_R : q.flip.R = -q.R := by
  simp only [R,flip_left,flip_right,neg_sub]
  rfl

def F := x K^2-MvPolynomial.C q.drift*x K-y K
def D := q.F^2-4*MvPolynomial.C q.left*MvPolynomial.C q.right*x K

theorem sum : subst q.Z q.H q.F = MvPolynomial.C q.left*q.v+MvPolynomial.C q.right*q.u := by
  simp only [F,map_sub,map_pow,map_mul,subst_x,subst_y,subst_C,H]
  ring

theorem square : q.R^2 = subst q.Z q.H q.D := by
  rw [D,map_sub,map_pow,q.sum,map_mul,map_mul,map_mul,map_ofNat,subst_C,subst_C,subst_x,R,Z]
  ring

def Rep (P : Plane K) := ∃ A B, P = form q.Z q.H q.R A B

variable {q}

theorem Rep.add (h : q.Rep P) (k : q.Rep Q) : q.Rep (P+Q) := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨U,V,rfl⟩ := k
  exact ⟨A+U,B+V,by simp only [form,map_add];ring⟩

theorem Rep.sub (h : q.Rep P) (k : q.Rep Q) : q.Rep (P-Q) := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨U,V,rfl⟩ := k
  exact ⟨A-U,B-V,by simp only [form,map_sub];ring⟩

theorem Rep.mul (h : q.Rep P) (k : q.Rep Q) : q.Rep (P*Q) := by
  obtain ⟨A,B,rfl⟩ := h
  obtain ⟨U,V,rfl⟩ := k
  exact ⟨A*U+q.D*B*V,A*V+B*U,by simp only [form,map_add,map_mul,← q.square];ring⟩

theorem Rep.div (h : q.Rep (MvPolynomial.C c*P)) (hn : c ≠ 0) : q.Rep P := by
  have hh : q.Rep (MvPolynomial.C c⁻¹) := ⟨MvPolynomial.C c⁻¹,0,by simp [form]⟩
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] using hh.mul h

variable (q) [CharZero K]

theorem rep_u : q.Rep q.u := by
  apply Rep.div (c := 2*q.right) _ (mul_ne_zero (by norm_num) q.right_ne)
  exact ⟨q.F,1,by rw [form,q.sum,map_one,R,map_mul,map_ofNat];ring⟩

theorem rep_v : q.Rep q.v := by
  apply Rep.div (c := 2*q.left) _ (mul_ne_zero (by norm_num) q.left_ne)
  exact ⟨q.F,-1,by rw [form,q.sum,map_neg,map_one,R,map_mul,map_ofNat];ring⟩

omit [CharZero K] in
theorem rep_C (c : K) : q.Rep (MvPolynomial.C c) :=
  ⟨MvPolynomial.C c,0,by simp [form]⟩

theorem rep_x : q.Rep (x K) := by
  apply Rep.div (c := q.gap) _ q.gap_ne
  rw [show MvPolynomial.C q.gap*x K = q.v-q.u-MvPolynomial.C q.off by
    simp only [gap,off,u,v,linear,map_sub];ring]
  exact (q.rep_v.sub q.rep_u).sub (q.rep_C _)

theorem rep (P : Plane K) : q.Rep P := by
  have hy : q.Rep (y K) := by
    rw [show y K = q.u+MvPolynomial.C q.l+MvPolynomial.C q.z*x K by rw [u,linear];ring]
    exact (q.rep_u.add (q.rep_C _)).add ((q.rep_C _).mul q.rep_x)
  induction P using MvPolynomial.induction_on with
  | C c => exact q.rep_C c
  | add _ _ hp hq => exact hp.add hq
  | mul_X P i hp =>
    apply hp.mul
    fin_cases i
    · exact q.rep_x
    exact hy

end Atlas

end J2.TwinFour
