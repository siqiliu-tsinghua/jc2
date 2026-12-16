module

public import J2.PrimeCorner.Reduction

/-! # The two logarithmic derivatives at the prime 23 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Good

scoped instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

variable {K E : Type*} [Field K] [Field E] {f g l : Polynomial K} {J : K}

structure Pure (f g : Polynomial K) (J : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree ≤ 9
  dg : g.natDegree ≤ 14
  jn : J ≠ 0
  eqn : GD.theta 3 2 f g = C J*X^23

abbrev Special [CharP E 23] (f g l : Polynomial E) :=
  PrimeCorner.Reduction 3 2 23 9 14 5 20 f g l

theorem Pure.reduce [CharZero K] [IsAlgClosed K] [CharP E 23]
    (h : Pure f g J) {A : ValuationSubring K} (φ : A →+* E) :
    ∃ (a : K) (F G : Polynomial A) (l : Polynomial E),
      a ≠ 0 ∧ F.map A.subtype = Good.dilate a f ∧ G.map A.subtype = Good.dilate a g ∧
      Special (F.map φ) (G.map φ) l := by
  exact PrimeCorner.reduce (m := 3) (n := 2) (p := 23) (d := 9) (e := 14) (w := 5) (v := 20)
    (by decide) (by decide) rfl (by decide)
    h.f0 h.g0 h.df h.dg (by decide) h.jn h.eqn φ

variable [CharP K 23]

theorem Special.vanish (h : Special f g l) :
    Good.bracket 3 2 f g = 0 ∧ Good.bracket 2 1 g l = 0 := by
  exact PrimeCorner.Reduction.vanish h

theorem Special.orders (h : Special f g l) (z : K) :
    3*f.rootMultiplicity z % 23 = 2*g.rootMultiplicity z % 23 ∧
    2*g.rootMultiplicity z % 23 = l.rootMultiplicity z := by
  exact PrimeCorner.Reduction.orders h (by decide) z

def Kind (i j k : ℕ) : Prop :=
  (i = 1 ∧ j = 13 ∧ k = 3) ∨ (i = 8 ∧ j = 12 ∧ k = 1) ∨ (i = 9 ∧ j = 2 ∧ k = 4)

theorem kind_aux {i j k : ℕ} (hi : i ≤ 9) (hj : j ≤ 14) (hk : k ≤ 5)
    (h₁ : 3*i%23 = 2*j%23) (h₂ : 2*j%23 = k) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  have ha : 3*i = k ∨ 3*i = k+23 := by omega
  have hb : 2*j = k ∨ 2*j = k+23 := by omega
  have hx : (i = 0 ∧ j = 0 ∧ k = 0) ∨ i = 1 ∨ i = 8 ∨ i = 9 := by omega
  rcases hx with h|rfl|rfl|rfl
  · exact .inl h
  all_goals right; simp [Kind]; omega

theorem Special.kind (h : Special f g l) (z : K) :
    (f.rootMultiplicity z = 0 ∧ g.rootMultiplicity z = 0 ∧ l.rootMultiplicity z = 0) ∨
      Kind (f.rootMultiplicity z) (g.rootMultiplicity z) (l.rootMultiplicity z) :=
  kind_aux ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl) (h.orders z).1 (h.orders z).2

end J2.Fourteen23
