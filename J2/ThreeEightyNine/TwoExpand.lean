module

public import J2.ThreeEightyNine.TwoForms

/-! # Second and third terms of the tests in each exterior chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

namespace Forms

variable (m : Forms A b F)

def drift (a : Arc K) := 2*(a.c-b)+m.B

omit [CharZero K] [IsAlgClosed K]

theorem outer_H (w : Arc K) (hz : z^2 = A) (p : K) :
    Van 4 (w.view z (m.H₂ p) - MvPolynomial.C (z*m.drift w)*x K^2 -
      MvPolynomial.C (2*z*w.w)*x K^3) := by
  let d := MvPolynomial.C (w.c-b)+MvPolynomial.C w.w*x K+x K^2*w.tail
  refine ⟨d^2+MvPolynomial.C m.B*d+MvPolynomial.C (m.U-p)+2*MvPolynomial.C z*w.tail,?_⟩
  have he : (MvPolynomial.C A : Plane K) = MvPolynomial.C z ^ 2 := by rw [← hz,map_pow]
  simp only [H₂,line2,Arc.view,drift,d,map_add,map_sub,map_pow,map_mul,subst_x,
    subst_y,subst_C,map_ofNat,he]
  ring

theorem side_H (w : Arc K) (hz : z^2 = A) (p : K) (he : m.drift w = 0) :
    Van 3 (w.side z (m.H₂ p)) := by
  let d := MvPolynomial.C (w.c-b)+x K*y K
  have h : Van 3 (w.side z (m.H₂ p) - MvPolynomial.C (z*m.drift w)*x K^2) := by
    refine ⟨x K*(d^2+MvPolynomial.C m.B*d+MvPolynomial.C (m.U-p))+2*MvPolynomial.C z*y K,?_⟩
    have hA : (MvPolynomial.C A : Plane K) = MvPolynomial.C z ^ 2 := by rw [← hz,map_pow]
    simp only [H₂,line2,Arc.side,drift,d,map_add,map_sub,map_pow,map_mul,subst_x,
      subst_y,subst_C,map_ofNat,hA]
    ring
  simpa only [he,mul_zero,map_zero,zero_mul,sub_zero] using h

theorem side_q (w : Arc K) (hz : z^2 = A) (he : m.drift w = 0) :
    Van 3 (w.side z m.q) := by
  rw [q,map_add,map_mul,map_mul,map_pow,Arc.side_x,← pow_mul]
  exact ((m.side_H w hz 0 he).left _).add (((Van.pure 6).left _).low (by decide))

theorem second_H (w : Arc K) (hz : z^2 = A) (p : K) :
    Term 2 w.gap (w.view z (m.H₂ p)) (z*m.drift w) := by
  have h := m.outer_H w hz p
  by_cases he : w.w = 0
  · simpa only [show w.gap = 2 by simp [Arc.gap,he],he,mul_zero,map_zero,zero_mul,sub_zero,Term] using h
  have h₁ := (h.low (by decide : 3 ≤ 4)).add ((Van.pure 3).left (MvPolynomial.C (2*z*w.w)))
  simpa only [sub_add_cancel,Term,Arc.gap,ite_eq_right he] using h₁

theorem third_H (w : Arc K) (hz : z^2 = A) (p : K) (he : m.drift w = 0) :
    Term 3 1 (w.view z (m.H₂ p)) (2*z*w.w) := by
  simpa only [he,mul_zero,map_zero,zero_mul,sub_zero,Term] using m.outer_H w hz p

theorem second_q (w : Arc K) (hz : z^2 = A) :
    Term 2 w.gap (w.view z m.q) (z*(z*m.drift w)) := by
  rw [q,map_add,map_mul,map_mul,map_pow,Arc.view_x,← pow_mul]
  have hd : Van (2+w.gap) (w.view z (MvPolynomial.C m.D)*x K^(2*3)) :=
    ((Van.pure _).left _).low (by have := w.two; omega)
  simpa only [zero_add,add_zero] using
    (((w.line z b).low w.two).mul (m.second_H w hz 0)).add hd.start

theorem third_q (w : Arc K) (hz : z^2 = A) (he : m.drift w = 0) :
    Term 3 1 (w.view z m.q) (z*(2*z*w.w)) := by
  rw [q,map_add,map_mul,map_mul,map_pow,Arc.view_x,← pow_mul]
  have hd : Van (3+1) (w.view z (MvPolynomial.C m.D)*x K^(2*3)) :=
    ((Van.pure _).left _).low (by decide)
  simpa only [zero_add,add_zero] using
    (((w.line z b).low (by decide : 1 ≤ 2)).mul (m.third_H w hz 0 he)).add hd.start

end Forms

theorem Twin.calibrate (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hf : Mother f F L W c) (m : Forms A b F) (hz : z^2 = A) :
    m.drift (a z) = 0 := by
  have hn : z ≠ 0 := fun he => g.ne (by rw [← hz,he]; simp)
  have ht := m.test_q.base g (l:=724) (by decide)
  have he : row T 3 F = 0 := by
    simpa using g.toThree.full_denominator hf (r:=0) (by decide) 1
  rw [he] at ht
  have ht' := ((Jet.line b).mul m.test_q).beside g (l:=724) (by decide) (by decide)
  have hh := g.compare_term h hz (r:=1) (by decide) ht ht' (m.mid_q.low (by decide))
    (fun s hs => (m.second_q (a s) hs).order) (fun _ _ _ => Van.nil _) (m.second_q (a z) hz)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)).resolve_left hn

end J2.ThreeEightyNine.Eights
