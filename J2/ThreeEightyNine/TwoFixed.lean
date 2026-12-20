module

public import J2.ThreeEightyNine.TwoActive

/-! # Constant coefficients below order nine on the marked chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

/-- Below order i the coefficients do not depend on the remaining variable. -/
def Fixed (i : ℕ) (G : Plane K) := Van i (G-subst (x K) 0 G)

namespace Fixed

omit [CharZero K] [IsAlgClosed K]

theorem top (h : Fixed i G) (hv : Van j G) (he : j+1 ≤ i) :
    ∃ t : K, Term j 1 G t := by
  obtain ⟨V,hV⟩ := hv
  refine ⟨(border V).eval 0,?_⟩
  have hu : Van 1 (subst (x K) 0 V-MvPolynomial.C ((border V).eval 0)) := by
    rw [Van,pow_one]
    apply x_dvd
    rw [map_sub,border_subst,map_zero,border_C,show (0:K[X])=C 0 by simp,Polynomial.comp_C,sub_self]
    simp
  have hm := (Van.pure j).mul hu
  have h₀ : Van (j+1) (G-subst (x K) 0 G) := Van.low h he
  unfold Term
  convert h₀.add hm using 1
  rw [hV,map_mul,map_pow,subst_x]
  ring

theorem transport (h : Van i G) : Van i (subst (x K) 0 G) := by
  simpa only [map_pow,subst_x,Van] using _root_.map_dvd (subst (x K) (0 : Plane K))
    (show x K^i ∣ G from h)

theorem mul (h : Fixed i G) (k : Fixed i H) (hg : Van j G) (hh : Van j H) :
    Fixed (i+j) (G*H) := by
  have h₁ := Van.mul h hh
  have h₂ := Van.mul k (transport hg)
  unfold Fixed
  rw [map_mul]
  convert h₁.add h₂ using 1
  ring

theorem line (hw : w.w ≠ 0) (z b : K) : Fixed 6 (w.view z (line2 b)) := by
  obtain ⟨d,e,hd⟩ := w.smooth hw
  refine ⟨y K,?_⟩
  simp only [line2,Arc.view,map_add,map_sub,map_mul,map_pow,subst_x,subst_C,subst_y,hd]
  ring

theorem quad (hw : w.w ≠ 0) (z : K) (m : Forms A b F) (p : K) :
    Fixed 6 (w.view z (m.H₂ p)) := by
  have hh : Van 6 (w.view z (line2 b)-subst (x K) 0 (w.view z (line2 b))) := line hw z b
  let Y := w.view z (line2 b)
  unfold Fixed
  rw [Forms.H₂,map_sub,map_add,map_add,map_pow,map_mul,map_mul,map_mul,map_pow,
    Arc.view_C,Arc.view_C,Arc.view_C,Arc.view_x]
  simp only [map_sub,map_add,map_mul,map_pow,subst_x,subst_C]
  convert hh.right (Y+subst (x K) 0 Y+MvPolynomial.C m.B*x K^2) using 1
  unfold Y
  ring

theorem cubic (hw : w.w ≠ 0) (z : K) (m : Forms A b F) : Fixed 6 (w.view z m.q) := by
  have hh : Fixed 6 (w.view z (line2 b)*w.view z (m.H₂ 0)) :=
    (line hw z b).mul (quad hw z m 0) (Van.nil _) (Van.nil _)
  unfold Fixed at *
  rw [Forms.q,map_add,map_mul,map_mul,map_pow,Arc.view_C,Arc.view_x]
  simp only [map_add,map_mul,map_pow,subst_x,subst_C,add_sub_add_right_eq_sub] at hh ⊢
  exact hh

theorem fifth (hw : w.w ≠ 0) (hz : z^2 = A) (m : Forms A b F) (he : m.drift w = 0)
    (p t : K) : Fixed 9 (w.view z (m.Q₅ p t)) := by
  have hh := (quad hw z m p).mul (cubic hw z m) (m.third_H w hz p he).order
    (m.third_q w hz he).order
  unfold Fixed at *
  rw [Forms.Q₅,map_sub,map_mul,map_mul,map_pow,Arc.view_C,Arc.view_x]
  simp only [map_sub,map_mul,map_pow,subst_x,subst_C,sub_sub_sub_cancel_right] at hh ⊢
  exact hh

end Fixed

end J2.ThreeEightyNine.Eights
