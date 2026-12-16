module

public import J2.PrimeCorner.Reduction
public import J2.ElevenFive.Constant
public import J2.Good.Pair
public import J2.OneFifty.Endgame

/-! # Allowed multiplicities of the reduced fifteenfold corner at 37 -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Good

variable {K : Type*} [Field K] {f g l u : K[X]} {a b t J : K}
    {i j k n : ℕ}
local notation "L" => Good.linear

scoped instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩

abbrev Special [CharP K 37] (f g l : K[X]) :=
  PrimeCorner.Reduction 3 2 37 15 22 8 34 f g l

/-- Multiplicities of a common site of the three reduced polynomials. -/
def Kind (i j k : ℕ) : Prop :=
  (i = 1 ∧ j = 20 ∧ k = 3) ∨ (i = 2 ∧ j = 3 ∧ k = 6) ∨ (i = 13 ∧ j = 1 ∧ k = 2) ∨
  (i = 14 ∧ j = 21 ∧ k = 5) ∨ (i = 15 ∧ j = 4 ∧ k = 8)

private theorem kinds (hi : i ≤ 15) (hj : j ≤ 22) (hk : k ≤ 8)
    (h₁ : 3*i%37 = 2*j%37) (h₂ : 2*j%37 = k) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  have ha : 3*i = k ∨ 3*i = k+37 := by omega
  have hb : 2*j = k ∨ 2*j = k+37 := by omega
  have he : (i = 0 ∧ j = 0 ∧ k = 0) ∨ i = 1 ∨ i = 2 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases he with h|rfl|rfl|rfl|rfl|rfl
  · exact .inl h
  all_goals right; simp [Kind]; omega

variable [CharP K 37]

namespace Special
variable (h : Special f g l)
include h

theorem at_point (t : K) :
    (f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 ∧ l.rootMultiplicity t = 0) ∨
      Kind (f.rootMultiplicity t) (g.rootMultiplicity t) (l.rootMultiplicity t) :=
  kinds ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl) (h.orders (by decide) t).1 (h.orders (by decide) t).2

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

theorem isolated (ha : site f g l a) (hb : site f g l b) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 ∧ l.rootMultiplicity t = 0 := by
  refine (h.at_point t).resolve_right fun ht => ?_
  have h₁ := (three_orders (Good.ne_zero h.f0) hab hat hbt).trans h.df
  have h₂ := (three_orders (Good.ne_zero h.g0) hab hat hbt).trans h.dg
  have h₃ := (three_orders (Good.ne_zero h.l0) hab hat hbt).trans h.dl
  unfold site Kind at ha hb
  unfold Kind at ht
  omega

theorem pair_kind (ha : site f g l a) (hb : site f g l b) (hab : a ≠ b) :
    (f.rootMultiplicity a = 13 ∧ g.rootMultiplicity a = 1 ∧ l.rootMultiplicity a = 2 ∧
      ((f.rootMultiplicity b = 2 ∧ g.rootMultiplicity b = 3 ∧ l.rootMultiplicity b = 6) ∨
       (f.rootMultiplicity b = 1 ∧ g.rootMultiplicity b = 20 ∧ l.rootMultiplicity b = 3))) ∨
    (f.rootMultiplicity b = 13 ∧ g.rootMultiplicity b = 1 ∧ l.rootMultiplicity b = 2 ∧
      ((f.rootMultiplicity a = 2 ∧ g.rootMultiplicity a = 3 ∧ l.rootMultiplicity a = 6) ∨
       (f.rootMultiplicity a = 1 ∧ g.rootMultiplicity a = 20 ∧ l.rootMultiplicity a = 3))) := by
  have h₁ := (other_order (Good.ne_zero h.f0) rfl hab).trans h.df
  have h₂ := (other_order (Good.ne_zero h.g0) rfl hab).trans h.dg
  have h₃ := (other_order (Good.ne_zero h.l0) rfl hab).trans h.dl
  unfold site Kind at ha hb
  omega

end Special

end J2.Fifteen37
