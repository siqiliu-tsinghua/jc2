module

public import J2.TwoTwenty.Head
public import J2.Good.Contract

/-! # An integral model and its two logarithmic derivatives at 31 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

scoped instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

variable {K E : Type*} [Field K] [Field E] {f g l : Polynomial K} {J : K}

structure Special [CharP E 31] (f g l : Polynomial E) : Prop extends
    Good.Balance 4 3 31 f g l where
  df : f.natDegree ≤ 13
  dg : g.natDegree ≤ 18
  dl : l.natDegree ≤ 23
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  test : ∀ t, l*(Good.linear t)^31 = g^3 →
    contract 31 (f^3*g^27)*((Good.linear t).map (frobenius E 31))^2 = g.map (frobenius E 31)

theorem Pure.reduce [CharZero K] [IsAlgClosed K] [CharP E 31]
    (h : Pure 3 4 f g J) {A : ValuationSubring K} (φ : A →+* E) :
    ∃ (a : K) (F G : Polynomial A) (l : Polynomial E),
      a ≠ 0 ∧ F.map A.subtype = Good.dilate a f ∧ G.map A.subtype = Good.dilate a g ∧
      Special (F.map φ) (G.map φ) l := by
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide : 0 < 4) (by decide : 0 < 3)
    (by decide : 0 < 31) h.f0 h.g0 h.jn h.eqn
  rw [h.df,h.dg] at hd
  have df : f.natDegree = 13 := h.df
  have dg : g.natDegree = 18 := h.dg
  have dl : l.natDegree ≤ 23 := by omega
  let b : Fin 3 → Polynomial K := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 23 := by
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
  have hs : Good.Balance 4 3 31 (w 0) (w 1) (w 2) := by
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
    exact hs.linear_contract φ (by decide : 31 = 3+(27+1)) t ht

variable [CharP K 31]

theorem Special.vanish (h : Special f g l) :
    Good.bracket 4 3 f g = 0 ∧ Good.bracket 3 1 g l = 0 := by
  have hp := CharP.cast_eq_zero (Polynomial K) 31
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  exact ⟨he.resolve_right (Good.ne_zero h.l0),hh⟩

theorem Special.orders (h : Special f g l) (z : K) :
    4*f.rootMultiplicity z % 31 = 3*g.rootMultiplicity z % 31 ∧
    3*g.rootMultiplicity z % 31 = l.rootMultiplicity z := by
  obtain ⟨h₁,h₂⟩ := h.vanish
  rw [Good.bracket_eq,GD.theta_eq,mul_eq_zero] at h₁ h₂
  have hfg := Good.orders 31 4 3 (Good.ne_zero h.f0) (Good.ne_zero h.g0)
    (by linear_combination sub_eq_zero.mp (h₁.resolve_left X_ne_zero)) z
  have hgl := Good.orders 31 3 1 (Good.ne_zero h.g0) (Good.ne_zero h.l0)
    (by linear_combination sub_eq_zero.mp (h₂.resolve_left X_ne_zero)) z
  have hl := (order_le_degree l z).trans h.dl
  rw [one_mul,Nat.mod_eq_of_lt (show l.rootMultiplicity z < 31 by omega)] at hgl
  exact ⟨hfg,hgl⟩

/-- All possible triples of multiplicities at a root of any member. -/
inductive Kind : ℕ → ℕ → ℕ → Prop
  | three : Kind 3 4 12
  | nine : Kind 9 12 5
  | twelve : Kind 12 16 17
  | ten : Kind 10 3 9
  | thirteen : Kind 13 7 21
  | two : Kind 2 13 8
  | five : Kind 5 17 20

theorem kind_aux {i j k : ℕ} (hi : i ≤ 13) (hj : j ≤ 18) (hk : k ≤ 23)
    (h₁ : 4*i%31 = 3*j%31) (h₂ : 3*j%31 = k) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  have ha : 4*i = k ∨ 4*i = k+31 := by omega
  have hb : 3*j = k ∨ 3*j = k+31 := by omega
  have hc : i = 0 ∨ i = 3 ∨ i = 9 ∨ i = 12 ∨ i = 10 ∨ i = 13 ∨ i = 2 ∨ i = 5 := by omega
  have hj' : j = (4*i*21)%31 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; omega
  all_goals
    right
    subst k j
    first | exact Kind.three | exact Kind.nine | exact Kind.twelve | exact Kind.ten |
      exact Kind.thirteen | exact Kind.two | exact Kind.five

theorem Special.kind (h : Special f g l) (z : K) :
    (f.rootMultiplicity z = 0 ∧ g.rootMultiplicity z = 0 ∧ l.rootMultiplicity z = 0) ∨
      Kind (f.rootMultiplicity z) (g.rootMultiplicity z) (l.rootMultiplicity z) :=
  kind_aux ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl) (h.orders z).1 (h.orders z).2

end J2.TwoTwenty
