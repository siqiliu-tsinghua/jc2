module

public import J2.FourHundred.AxisPeel

/-! # An implicit cubic equation on the finite axis to precision 24 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

def Equation (p q : K[X]) : Prop :=
  ∃ a b c d e f g : K, (q^3-p^5-
      C a*(p^3*q)-
      C b*(p*q^2)-
      C c*(p^4*1)-
      C d*(p^2*q)-
      C e*(1*q^2)-
      C f*(p^3*1)-
      C g*(p*q)).natDegree ≤ 21

theorem Fiber.equation21 [CharZero K] (g : Fiber P Q z J p q) : Equation p q := by
  have ha : Approx P (Q^3-P^5) 450 (q^3-p^5) := by
    simpa using (g.monomial (m := 450) (i := 0) (j := 3) rfl (by decide)).sub
      (g.monomial (m := 450) (i := 5) (j := 0) rfl (by decide))
  obtain ⟨_,h0⟩ := g.block ha (n := 420) (by decide) (by decide) (by intros; omega) (by
    rw [map_sub,map_pow,map_pow,g.first,g.second,← pow_mul,← pow_mul,sub_self])
  obtain ⟨a,_,h1⟩ := g.correct h0 (i := 3) (j := 1) (n := 390)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨b,_,h2⟩ := g.correct h1 (i := 1) (j := 2) (n := 360)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨c,_,h3⟩ := g.correct h2 (i := 4) (j := 0) (n := 330)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨d,_,h4⟩ := g.correct h3 (i := 2) (j := 1) (n := 300)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨e,_,h5⟩ := g.correct h4 (i := 0) (j := 2) (n := 270)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨f,_,h6⟩ := g.correct h5 (i := 3) (j := 0) (n := 240)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  obtain ⟨g,_,h7⟩ := g.correct h6 (i := 1) (j := 1) (n := 219)
    (by decide) (by decide) (by intros; omega) rfl (by decide)
  refine ⟨a,b,c,d,e,f,g,?_⟩
  have hd := h7.image.degree
  simp only [pow_one,pow_zero] at hd
  omega

end J2.FourHundred.Axis
