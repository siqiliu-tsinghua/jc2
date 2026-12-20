module

public import J2.Poles.DirectCover
public import J2.Orbit360.FiveEightShape
public import J2.GD.TerminalValue

/-! # Two possible constants for the ratio of the fourth and sixth powers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Doubles
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b c d e J u v : K} {f g A B L S : K[X]} {i j : ℕ}

open GD Orbit360.FiveEight

def Color (t : K) := 3*t^2-6*t+5 = 0

omit [IsAlgClosed K] in
theorem color (h : Direct.Point 5 8 2 5 1 6 4 u J v) (hj : J ≠ 0) :
    v ≠ 0 ∧ ∃ t : K, Color t ∧ 5*v^5*u^3*((t+1)*(3*t+1)) = 16*J := by
  obtain ⟨A,B,R,he,hd,hr,hdiv⟩ := h
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
  obtain ⟨f,g,h⟩ := he.compress (by simp [hj]) (by decide) (by decide) (by decide)
    (q:=5) rfl
  have hf : f.natDegree ≤ 2 := by have := h.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := h.large.low; omega
  obtain ⟨a,ha,h₁⟩ := h.bracket
  have hn := quadratic_source ha h.rp h.small.base h.large.base (by omega) h₁ hf (by decide)
  obtain ⟨h₃,h₄⟩ := coeff₃ h.jet hf hg
  have hh := h.high hf hg rfl rfl
  norm_num [h₃] at hh
  rw [eq_div_iff (by simp [h.unit])] at hh
  let t := 10*f.coeff 2/f.coeff 1^2-1
  have ht : Color t := by
    unfold Color t
    field_simp
    linear_combination 2*h₄
  have hJ : J = u^13*f.coeff 1^5*(2*(t+1)*(3*t+1)/625) := by
    unfold t
    field_simp
    linear_combination -125*hh
  obtain ⟨l,hl⟩ := jet_exists (f:=f) 2 2 (by decide : 0 < 5) h.jet.base
  have hv := h.coefficient (p:=4) (j:=6) (w:=0) (d:=1) (by decide) (by decide) (by decide)
    rfl rfl hd hr (by simpa using hdiv) hl
  have hx := hl.first_coeff (by decide)
  norm_num at hx
  have hu : v = u^2*(2*f.coeff 1/5) := by
    apply mul_left_cancel₀ (pow_ne_zero 30 h.unit)
    linear_combination -hv + u^32*hx/5
  refine ⟨by rw [hu]; simp [h.unit,hn], t,ht,?_⟩
  rw [hJ,hu]
  ring

end J2.ThreeNinetyFive.Doubles
