module

public import J2.Twenty345.Twins.Cubic

/-! # Comparison of the two local phases through first order -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {R ι : Type*} [CommRing R] [Nontrivial R] [CharP R 5]
    {t : Finset ι} {m : ι → ℕ} {y : ι → R} {i j : ι} {v α β b l c : R}

omit [Nontrivial R] in
theorem solve_clock (hv : IsUnit v) (ha : α^2 = 0)
    (h₃ : 2*b+l = 0) (h₂ : -1-2*b*l+2*c = 0)
    (h₁ : 2*b-2*l-b*c+v*α = 0) (h₀ : b*l+2*c-v = 0) :
    b = -2*α ∧ l = -2*b ∧ c = -2 := by
  have he : v*(3*b+α) = 0 := by grind only
  have hh : 3*b+α = 0 := hv.mul_left_cancel (by rw [he,mul_zero])
  clear hv he
  grind only

omit [Nontrivial R] in
theorem end_phase (x : R) (hx : x^2 = 1) (ha : α^2 = 0)
    (hab : α*β = 0) (hg : b = -2*α) (hl : l = -2*b) (hc : c = -2) :
    ((derivative (X^2-1)).eval x)^2*(X+C b).eval x^6*(X^2+C l*X+C c).eval x^3*
      (1+β*x) = 1+(α+β)*x := by
  have hh : b^2 = 0 := by grind only
  have h₁ : (x+b)^6 = 1+b*x := by grind only
  have h₂ : (x^2+l*x+c)^3 = -(1+b*x) := by grind only
  norm_num [derivative_pow,eval_add,eval_mul,eval_pow,map_ofNat]
  rw [h₁,h₂]
  grind only

theorem read (hs : Shape t m 2 1 2 0)
    (hu : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsUnit (y i-y j))
    (ht : part t y m 3 = X^2-1) (hi : i ∈ t ∧ m i = 3) (hj : j ∈ t ∧ m j = 3)
    (hy : y i = 1 ∧ y j = -1) (hv : IsUnit v) (ha : α^2 = 0)
    (hab : α*β = 0)
    (h : ∀ k ∈ t, (sign m k : R)*gap t y k = v*(1-α*y k))
    (hp : phase t y m i*(1+β*y i) = phase t y m j*(1+β*y j)) : α+β = 0 := by
  obtain ⟨b,hd⟩ := linear_part hs.doubles y
  obtain ⟨l,c,hl⟩ := quadratic_part hs.singles y
  have he (k : ι) (hk : k ∈ t) : (2*b+l)*y k^3+(-1-2*b*l+2*c)*y k^2+
      (2*b-2*l-b*c+v*α)*y k+(b*l+2*c-v) = 0 := by
    have hh := h k hk
    rw [weight_at hs.upper hk,ht,hd,hl,part_empty _ hs.extra,expand_clock] at hh
    linear_combination hh
  obtain ⟨h₃,h₂,h₁,h₀⟩ := cubic (shape_card hs) hu he
  obtain ⟨hb',hl',hc'⟩ := solve_clock hv ha h₃ h₂ h₁ h₀
  rw [phase_triple hs.upper y hi.1 hi.2,phase_triple hs.upper y hj.1 hj.2,ht,hd,hl,
    end_phase _ (by rw [hy.1,one_pow]) ha hab hb' hl' hc',
    end_phase _ (by rw [hy.2,neg_sq,one_pow]) ha hab hb' hl' hc',hy.1,hy.2] at hp
  grind only

end J2.Twenty345.Twins
