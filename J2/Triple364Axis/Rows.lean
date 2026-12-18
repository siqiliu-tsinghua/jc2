module

public import J2.GD.Triples.Factor
public import J2.Poles.Nodes

/-! # Clock constraints on the positions of three orbits of triple roots -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

structure Rows (A B R y v : K) : Prop where
  top : -5*A+7*y = 0
  next : 2*A*y-10*B+14*v = 0
  low : 9*A*v-3*B*y-15*R = 0
  last : 4*B*v-8*R*y = 0

theorem cases_rows (h : Rows A₀ B₀ D₀ u v) :
    (7*B₀ = 2*A₀^2 ∧ 49*D₀ = A₀^3) ∨ (7*B₀ = 3*A₀^2 ∧ 49*D₀ = 3*A₀^3) := by
  have hy := h.top
  have hv : 49*v = 35*B₀-5*A₀^2 := by linear_combination 7/2*h.next-A₀*hy
  have hr : 147*D₀ = 42*A₀*B₀-9*A₀^3 := by
    linear_combination -49/5*h.low+9/5*A₀*hv-21/5*B₀*hy
  have hb : (2*A₀^2-7*B₀)*(3*A₀^2-7*B₀) = 0 := by
    linear_combination 7/20*(49*h.last-4*B₀*hv+56*D₀*hy+40/21*A₀*hr)
  rcases mul_eq_zero.mp hb with hb|hb
  · left
    exact ⟨by linear_combination -hb,by linear_combination hr/3-2*A₀*hb⟩
  right
  exact ⟨by linear_combination -hb,by linear_combination hr/3-2*A₀*hb⟩

theorem separate (h : Rows A₀ B₀ D₀ u v) (hr : D₀ ≠ 0)
    (hl : c^3+A₀*c^2+B₀*c+D₀ = 0) :
    A₀^4-4*A₀^2*B₀+2*B₀^2+4*A₀*D₀+(A₀^3-3*A₀*B₀+3*D₀)*c ≠ 0 := by
  intro he
  rcases cases_rows h with ⟨hb,hd⟩|⟨hb,hd⟩
  · have ha : A₀ ≠ 0 := by intro e; apply hr; rw [e] at hd; linear_combination hd/49
    have hx : A₀+2*c = 0 := by
      apply mul_left_cancel₀ (show 5*A₀^3 ≠ 0 by simp [ha])
      linear_combination 49*he-(14*B₀-24*A₀^2-21*A₀*c)*hb-(4*A₀+3*c)*hd
    apply pow_ne_zero 3 ha
    linear_combination 392*hl-56*c*hb-8*hd-(196*c^2+98*A₀*c+7*A₀^2)*hx
  have ha : A₀ ≠ 0 := by intro e; apply hr; rw [e] at hd; linear_combination hd/49
  have hx : A₀+c = 0 := by
    apply mul_left_cancel₀ (show -5*A₀^3 ≠ 0 by simp [ha])
    linear_combination 49*he-(14*B₀-22*A₀^2-21*A₀*c)*hb-(4*A₀+3*c)*hd
  apply pow_ne_zero 3 ha
  linear_combination (-49*hl+7*c*hb+hd+(49*c^2+21*A₀^2)*hx)/18

theorem different (h : Rows (-(a+b)-c) (a*b+(a+b)*c) (-(a*b)*c) u v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a^3*(a-c)+b^3*(b-c) ≠ 0 := by
  intro he
  exact separate (c := c) h (by simp [ha,hb,hc]) (by ring) (by linear_combination he)

end J2.Triple364Axis
