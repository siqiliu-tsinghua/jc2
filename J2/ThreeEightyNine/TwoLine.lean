module

public import J2.ThreeEightyNine.TwoTerm

/-! # The translated linear factor and the nonzero quadratic moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K}

def line2 (b : K) := y K - MvPolynomial.C b*x K

omit [CharZero K] [IsAlgClosed K] in
theorem Jet.single (u : K) (d : ℕ) : Jet K d (MvPolynomial.C u*x K^d) (C u) 0 0 := by
  have he : pack d (C u) = MvPolynomial.C u*x K^d := by simpa using pack_single d 0 u
  rw [← he]
  exact .top (by simp)

omit [CharZero K] [IsAlgClosed K] in
theorem Jet.line (b : K) : Jet K 1 (line2 b) (X-C b) 0 0 := by
  have he : pack 1 (X:K[X]) = y K := by simpa using pack_single 1 1 (1:K)
  have hy : Jet K 1 (y K) X 0 0 := he ▸ Jet.top (by simp : (X:K[X]).natDegree ≤ 1)
  simpa [line2] using hy.sub (Jet.single b 1)

omit [CharZero K] [IsAlgClosed K] in
@[simp] theorem mid_line (b : K) : mid b (line2 b) = x K^3*y K := by
  simp [mid,line2]

namespace Arc

open Classical in
def gap (w : Arc K) := if w.w = 0 then 2 else 1

omit [CharZero K] [IsAlgClosed K]

theorem one (w : Arc K) : 1 ≤ w.gap := by unfold gap; split <;> decide
theorem two (w : Arc K) : w.gap ≤ 2 := by unfold gap; split <;> decide

@[simp] theorem view_x (w : Arc K) (z : K) : w.view z (x K) = x K^2 := subst_x _ _
@[simp] theorem view_C (w : Arc K) (z t : K) :
    w.view z (MvPolynomial.C t) = MvPolynomial.C t := subst_C _ _ _

@[simp] theorem side_x (w : Arc K) (z : K) : w.side z (x K) = x K^2 := subst_x _ _
@[simp] theorem side_C (w : Arc K) (z t : K) :
    w.side z (MvPolynomial.C t) = MvPolynomial.C t := subst_C _ _ _

theorem line (w : Arc K) (z b : K) : Term 0 2 (w.view z (line2 b)) z := by
  unfold Term Van
  simp only [view,line2,map_sub,map_mul,subst_x,subst_y,subst_C,pow_zero,mul_one]
  refine ⟨MvPolynomial.C (w.c-b)+MvPolynomial.C w.w*x K+x K^2*w.tail,?_⟩
  rw [map_sub]
  ring

theorem clear (h : Van (2*r+w.gap) (w.view z G))
    (hs : w.w = 0 → Van (2*r-2) (w.side z G)) : w.Clear z (723+r) G := by
  refine ⟨h.low (by have := w.one; omega),fun he => ⟨h.low ?_,(hs he).low (by omega)⟩⟩
  simp only [gap,ite_eq_left he]
  omega

end Arc

theorem Twin.line_moment (g : Twin P Q R T f J A n) (b : K) :
    row T 3 ((X-C b)^2) = entry (T 2) 3 65 := by
  have hh (j : ℕ) (hj : j < 2) : row T 3 (X^j) = 0 := by
    rw [row_pow]
    by_contra hn
    have := g.toThree.support (r:=0) hn
    omega
  rw [show (X-C b)^2 = X^2-C (2*b)*X^1+C (b^2)*X^0 by
      simp only [map_pow,map_mul,map_ofNat]; ring,
    map_add,map_sub,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
    hh 0 (by decide),hh 1 (by decide),smul_zero,smul_zero,add_zero,sub_zero,row_pow]

end J2.ThreeEightyNine.Eights
