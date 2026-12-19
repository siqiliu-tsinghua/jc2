module

public import J2.PrimeCorner.Reduction
public import J2.Good.Pair
public import J2.ElevenFive.Constant
public import J2.OneFifty.Endgame

/-! # The reduced angular polynomials at the order 23 of the Euler bracket -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Good

variable {K : Type*} [Field K]
    {f g l u : K[X]} {a b t J : K} {i j k n : ℕ}

scoped instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

abbrev Special [CharP K 23] (f g l : K[X]) :=
  PrimeCorner.Reduction 7 3 23 7 16 26 19 f g l

def Kind (i j k : ℕ) : Prop :=
  (i = 0 ∧ j = 0 ∧ k = 23) ∨ (i = 1 ∧ j = 10 ∧ k = 7) ∨
  (i = 3 ∧ j = 7 ∧ k = 21) ∨ (i = 5 ∧ j = 4 ∧ k = 12) ∨
  (i = 6 ∧ j = 14 ∧ k = 19) ∨ (i = 7 ∧ j = 1 ∧ (k = 3 ∨ k = 26))

theorem kinds (hi : i ≤ 7) (hj : j ≤ 16) (hk : k ≤ 26)
    (h₁ : 7*i%23 = 3*j%23) (h₂ : 3*j%23 = k%23) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  rw [← h₁] at h₂
  interval_cases i <;> norm_num [Kind] at h₁ h₂ ⊢ <;> omega

variable [CharP K 23]

namespace Special
variable (h : Special f g l)
include h

theorem at_point (t : K) :
    (f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 ∧ l.rootMultiplicity t = 0) ∨
      Kind (f.rootMultiplicity t) (g.rootMultiplicity t) (l.rootMultiplicity t) := by
  obtain ⟨h₁,h₂⟩ := h.vanish
  rw [bracket_eq,GD.theta_eq,mul_eq_zero] at h₁ h₂
  apply kinds ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl)
  · exact Good.orders 23 7 3 (Good.ne_zero h.f0) (Good.ne_zero h.g0)
      (by linear_combination sub_eq_zero.mp (h₁.resolve_left X_ne_zero)) t
  · simpa only [one_mul] using Good.orders 23 3 1 (Good.ne_zero h.g0) (Good.ne_zero h.l0)
      (by linear_combination sub_eq_zero.mp (h₂.resolve_left X_ne_zero)) t

theorem active_kind [IsAlgClosed K] :
    ∃ a : K, a ≠ 0 ∧ Kind (f.rootMultiplicity a) (g.rootMultiplicity a) (l.rootMultiplicity a) := by
  rcases h.active with hf|hg|hl
  · obtain ⟨a,ha,he⟩ := Good.get_root h.f0 hf
    exact ⟨a,ha,(h.at_point a).resolve_left fun hz => he.ne' hz.1⟩
  · obtain ⟨a,ha,he⟩ := Good.get_root h.g0 hg
    exact ⟨a,ha,(h.at_point a).resolve_left fun hz => he.ne' hz.2.1⟩
  obtain ⟨a,ha,he⟩ := Good.get_root h.l0 hl
  exact ⟨a,ha,(h.at_point a).resolve_left fun hz => he.ne' hz.2.2⟩

def site (f g l : K[X]) (t : K) :=
  Kind (f.rootMultiplicity t) (g.rootMultiplicity t) (l.rootMultiplicity t)

theorem pair_kind (ha : site f g l a) (hb : site f g l b) (hab : a ≠ b) :
    (f.rootMultiplicity a = 0 ∧ f.rootMultiplicity b = 7) ∨
    (f.rootMultiplicity a = 7 ∧ f.rootMultiplicity b = 0) ∨
    (f.rootMultiplicity a = 1 ∧ f.rootMultiplicity b = 5) ∨
    (f.rootMultiplicity a = 5 ∧ f.rootMultiplicity b = 1) := by
  have h₁ := (other_order (Good.ne_zero h.f0) rfl hab).trans h.df
  have h₂ := (other_order (Good.ne_zero h.g0) rfl hab).trans h.dg
  have h₃ := (other_order (Good.ne_zero h.l0) rfl hab).trans h.dl
  unfold site Kind at ha hb
  omega

theorem isolated (ha : site f g l a) (hb : site f g l b) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 ∧ l.rootMultiplicity t = 0 := by
  refine (h.at_point t).resolve_right fun ht => ?_
  have h₁ := h.pair_kind ha hb hab
  have h₂ := h.pair_kind ha ht hat
  have h₃ := h.pair_kind hb ht hbt
  omega

end Special

end J2.ThreeEightyNine.Seven
