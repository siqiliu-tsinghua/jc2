module

public import J2.Good.Specialize
public import J2.Good.Contract

/-! # The two derivatives at 29 and the possible multiplicities of a 3 to 5 angle -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial

scoped instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

variable {K E : Type*} [Field K] [Field E] {f g l : Polynomial K} {J : K}

structure Pure (f g : Polynomial K) (J : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 11
  dg : g.natDegree = 18
  jn : J ≠ 0
  eqn : GD.theta 5 3 f g = C J*X^29

structure Special [CharP E 29] (f g l : Polynomial E) : Prop extends
    Good.Balance 5 3 29 f g l where
  df : f.natDegree ≤ 11
  dg : g.natDegree ≤ 18
  dl : l.natDegree ≤ 26
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  test : ∀ t, l*(Good.linear t)^29 = g^3 →
    contract 29 (f^4*g^25)*((Good.linear t).map (frobenius E 29))^2 = g.map (frobenius E 29)

theorem Pure.reduce [CharZero K] [IsAlgClosed K] [CharP E 29]
    (h : Pure f g J) {A : ValuationSubring K} (φ : A →+* E) :
    ∃ (a : K) (F G : Polynomial A) (l : Polynomial E),
      a ≠ 0 ∧ F.map A.subtype = Good.dilate a f ∧ G.map A.subtype = Good.dilate a g ∧
      Special (F.map φ) (G.map φ) l := by
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : 0 < 29) h.f0 h.g0 h.jn h.eqn
  rw [h.df,h.dg] at hd
  have df : f.natDegree = 11 := h.df
  have dg : g.natDegree = 18 := h.dg
  have dl : l.natDegree ≤ 26 := by omega
  let b : Fin 3 → Polynomial K := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 26 := by
    fin_cases i
    · exact df.le.trans (by decide)
    · exact dg.le.trans (by decide)
    · exact dl
  have hb₀ (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact hl.l0
  obtain ⟨a,w,ha,hw,i,j,hj,hx⟩ := Good.integral_family A b hb hb₀
    ⟨0,show f.natDegree ≠ 0 by omega⟩
  have hs : Good.Balance 5 3 29 (w 0) (w 1) (w 2) := by
    apply Good.Balance.of_map A.subtype A.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  refine ⟨a,w 0,w 1,(w 2).map φ,ha,hw 0,hw 1,hs.map φ,
    (Good.degree_reduce φ (hw 0)).trans df.le,(Good.degree_reduce φ (hw 1)).trans dg.le,
    (Good.degree_reduce φ (hw 2)).trans dl,?_,?_⟩
  · by_contra! he
    have hh : (w i).map φ = 1 := by
      fin_cases i
      · exact he.1
      · exact he.2.1
      · exact he.2.2
    have ht := congrArg (fun u => coeff u j) hh
    simp [hx,coeff_one,hj] at ht
  · intro t ht
    exact hs.linear_contract φ (by decide : 29 = 3+(25+1)) t ht

variable [CharP K 29]

theorem Special.vanish (h : Special f g l) :
    Good.bracket 5 3 f g = 0 ∧ Good.bracket 3 1 g l = 0 := by
  have hp := CharP.cast_eq_zero (Polynomial K) 29
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  exact ⟨he.resolve_right (Good.ne_zero h.l0),hh⟩

theorem Special.orders (h : Special f g l) (z : K) :
    5*f.rootMultiplicity z % 29 = 3*g.rootMultiplicity z % 29 ∧
    3*g.rootMultiplicity z % 29 = l.rootMultiplicity z := by
  obtain ⟨h₁,h₂⟩ := h.vanish
  rw [Good.bracket_eq,GD.theta_eq,mul_eq_zero] at h₁ h₂
  have hfg := Good.orders 29 5 3 (Good.ne_zero h.f0) (Good.ne_zero h.g0)
    (by linear_combination sub_eq_zero.mp (h₁.resolve_left X_ne_zero)) z
  have hgl := Good.orders 29 3 1 (Good.ne_zero h.g0) (Good.ne_zero h.l0)
    (by linear_combination sub_eq_zero.mp (h₂.resolve_left X_ne_zero)) z
  have hl := (order_le_degree l z).trans h.dl
  rw [one_mul,Nat.mod_eq_of_lt (show l.rootMultiplicity z < 29 by omega)] at hgl
  exact ⟨hfg,hgl⟩

/-- All possible triples of multiplicities at a root of any member. -/
inductive Kind : ℕ → ℕ → ℕ → Prop
  | three : Kind 3 5 15
  | six : Kind 6 10 1
  | nine : Kind 9 15 16
  | seven : Kind 7 2 6
  | ten : Kind 10 7 21
  | two : Kind 2 13 10
  | five : Kind 5 18 25

theorem kind_aux {i j k : ℕ} (hi : i ≤ 11) (hj : j ≤ 18) (hk : k ≤ 26)
    (h₁ : 5*i%29 = 3*j%29) (h₂ : 3*j%29 = k) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  have ha : 5*i = k ∨ 5*i = k+29 := by omega
  have hb : 3*j = k ∨ 3*j = k+29 := by omega
  have hc : i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9 ∨ i = 7 ∨ i = 10 ∨ i = 2 ∨ i = 5 := by omega
  have hj' : j = (5*i*10)%29 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; omega
  all_goals
    right
    subst k j
    first | exact Kind.three | exact Kind.six | exact Kind.nine | exact Kind.seven |
      exact Kind.ten | exact Kind.two | exact Kind.five

theorem Special.kind (h : Special f g l) (z : K) :
    (f.rootMultiplicity z = 0 ∧ g.rootMultiplicity z = 0 ∧ l.rootMultiplicity z = 0) ∨
      Kind (f.rootMultiplicity z) (g.rootMultiplicity z) (l.rootMultiplicity z) :=
  kind_aux ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl) (h.orders z).1 (h.orders z).2

end J2.ElevenFive
