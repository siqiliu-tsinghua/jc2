module

public import J2.TwoTwenty.Corner
public import J2.TwoTwenty.Reduction

/-! # Five possible multiplicities at the prime 31 for the two-to-five corner -/

@[expose] public section
noncomputable section
namespace J2.ShortNine
open Polynomial TwoTwenty

variable {K E : Type*} [Field K] [Field E] {f g l : Polynomial K} {J : K}

structure Special [CharP E 31] (f g l : Polynomial E) : Prop extends
    Good.Balance 5 2 31 f g l where
  df : f.natDegree ≤ 9
  dg : g.natDegree ≤ 22
  dl : l.natDegree ≤ 14
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1

theorem reduce [CharZero K] [IsAlgClosed K] [CharP E 31]
    (h : Pure 2 5 f g J) {A : ValuationSubring K} (φ : A →+* E) :
    ∃ (a : K) (F G : Polynomial A) (l : Polynomial E),
      a ≠ 0 ∧ F.map A.subtype = Good.dilate a f ∧ G.map A.subtype = Good.dilate a g ∧
      Special (F.map φ) (G.map φ) l := by
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide : 0 < 5) (by decide : 0 < 2)
    (by decide : 0 < 31) h.f0 h.g0 h.jn h.eqn
  rw [h.df,h.dg] at hd
  have df : f.natDegree = 9 := h.df
  have dg : g.natDegree = 22 := h.dg
  have dl : l.natDegree ≤ 14 := by omega
  let b : Fin 3 → Polynomial K := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ 22 := by
    fin_cases i
    · exact df.le.trans (by decide)
    · exact dg.le
    · exact dl.trans (by decide)
  have hb₀ (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact hl.l0
  obtain ⟨a,w,ha,hw,i,j,hj,hx⟩ := Good.integral_family A b hb hb₀
    ⟨0,show f.natDegree ≠ 0 by omega⟩
  have hs : Good.Balance 5 2 31 (w 0) (w 1) (w 2) := by
    apply Good.Balance.of_map A.subtype A.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  refine ⟨a,w 0,w 1,(w 2).map φ,ha,hw 0,hw 1,hs.map φ,
    (Good.degree_reduce φ (hw 0)).trans df.le,(Good.degree_reduce φ (hw 1)).trans dg.le,
    (Good.degree_reduce φ (hw 2)).trans dl,?_⟩
  · by_contra! he
    have hh : (w i).map φ = 1 := by
      fin_cases i
      · exact he.1
      · exact he.2.1
      · exact he.2.2
    have ht := congrArg (fun u => coeff u j) hh
    simp [hx,coeff_one,hj] at ht

variable [CharP K 31]

theorem Special.vanish (h : Special f g l) :
    Good.bracket 5 2 f g = 0 ∧ Good.bracket 2 1 g l = 0 := by
  have hp := CharP.cast_eq_zero (Polynomial K) 31
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  exact ⟨he.resolve_right (Good.ne_zero h.l0),hh⟩

theorem Special.orders (h : Special f g l) (z : K) :
    5*f.rootMultiplicity z % 31 = 2*g.rootMultiplicity z % 31 ∧
    2*g.rootMultiplicity z % 31 = l.rootMultiplicity z := by
  obtain ⟨h₁,h₂⟩ := h.vanish
  rw [Good.bracket_eq,GD.theta_eq,mul_eq_zero] at h₁ h₂
  have hfg := Good.orders 31 5 2 (Good.ne_zero h.f0) (Good.ne_zero h.g0)
    (by linear_combination sub_eq_zero.mp (h₁.resolve_left X_ne_zero)) z
  have hgl := Good.orders 31 2 1 (Good.ne_zero h.g0) (Good.ne_zero h.l0)
    (by linear_combination sub_eq_zero.mp (h₂.resolve_left X_ne_zero)) z
  have hl := (order_le_degree l z).trans h.dl
  rw [one_mul,Nat.mod_eq_of_lt (show l.rootMultiplicity z < 31 by omega)] at hgl
  exact ⟨hfg,hgl⟩

/-- The degree of the normalized difference of powers is at most fourteen.
This bounds the common residue of the two multiplicities. -/
inductive Kind : ℕ → ℕ → ℕ → Prop
  | one : Kind 1 18 5
  | two : Kind 2 5 10
  | seven : Kind 7 2 4
  | eight : Kind 8 20 9
  | nine : Kind 9 7 14

theorem kind_aux {i j k : ℕ} (hi : i ≤ 9) (hj : j ≤ 22) (hk : k ≤ 14)
    (h₁ : 5*i%31 = 2*j%31) (h₂ : 2*j%31 = k) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ Kind i j k := by
  have ha : 5*i = k ∨ 5*i = k+31 := by omega
  have hb : 2*j = k ∨ 2*j = k+31 := by omega
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have hj' : j = (5*i*16)%31 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · left; omega
  all_goals
    right
    subst k j
    first | exact Kind.one | exact Kind.two | exact Kind.seven | exact Kind.eight | exact Kind.nine

theorem Special.kind (h : Special f g l) (z : K) :
    (f.rootMultiplicity z = 0 ∧ g.rootMultiplicity z = 0 ∧ l.rootMultiplicity z = 0) ∨
      Kind (f.rootMultiplicity z) (g.rootMultiplicity z) (l.rootMultiplicity z) :=
  kind_aux ((order_le_degree _ _).trans h.df) ((order_le_degree _ _).trans h.dg)
    ((order_le_degree _ _).trans h.dl) (h.orders z).1 (h.orders z).2

end J2.ShortNine
