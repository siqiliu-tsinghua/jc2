module

public import J2.Good.Specialize
public import J2.Good.Contract

/-! # Prime reduction of an Euler bracket and its normalized difference -/

@[expose] public section
noncomputable section
namespace J2.PrimeCorner
open Polynomial Good

variable {K E : Type*} [Field K] [Field E] {f g l : K[X]} {J : K}
    {m n p d e w v : ℕ}

/-- The angular polynomials and the normalized difference after reduction
at a prime equal to the order of the Euler bracket. The last identity
retains information lost when that bracket vanishes modulo p. -/
structure Reduction (m n p d e w v : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (f g l : E[X]) : Prop extends Good.Balance m n p f g l where
  df : f.natDegree ≤ d
  dg : g.natDegree ≤ e
  dl : l.natDegree ≤ w
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  contraction : contract p (f^(m-1)*g^v) + contract p (X*derivative g*l*g^v) =
    contract p (l*g^(v+1)) + X*derivative (contract p (l*g^(v+1)))
  test : ∀ t, l*(Good.linear t)^p = g^n →
    contract p (f^(m-1)*g^v)*((Good.linear t).map (frobenius E p))^2 = g.map (frobenius E p)

variable [Fact (Nat.Prime p)]

theorem reduce [CharZero K] [IsAlgClosed K] [CharP E p]
    (hm : 0 < m) (hn : 0 < n) (hp : p = n+(v+1)) (hl : max (m*d) (n*e) ≤ p+w)
    (h₀ : f.coeff 0 = 1) (h₁ : g.coeff 0 = 1) (df : f.natDegree ≤ d) (dg : g.natDegree ≤ e)
    (he : e < p) (hj : J ≠ 0) (heq : GD.theta m n f g = C J*X^p)
    {A : ValuationSubring K} (φ : A →+* E) :
    ∃ (a : K) (F G : A[X]) (l : E[X]), a ≠ 0 ∧
      F.map A.subtype = Good.dilate a f ∧ G.map A.subtype = Good.dilate a g ∧
      Reduction m n p d e w v (F.map φ) (G.map φ) l := by
  obtain ⟨l,hu,hd⟩ := Good.balance hm hn (by omega) h₀ h₁ hj heq
  have hs := GD.theta_le m n f g
  rw [heq,natDegree_C_mul hj,natDegree_X_pow] at hs
  have dl : l.natDegree ≤ w := by
    have := Nat.mul_le_mul_left m df
    have := Nat.mul_le_mul_left n dg
    omega
  let b : Fin 3 → K[X] := ![f,g,l]
  have hb (i : Fin 3) : (b i).natDegree ≤ d+e+w := by
    fin_cases i
    · exact df.trans (by omega)
    · exact dg.trans (by omega)
    · exact dl.trans (by omega)
  have hb₀ (i : Fin 3) : (b i).coeff 0 = 1 := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hu.l0
  obtain ⟨a,F,ha,hF,i,j,hj,hx⟩ := Good.integral_family A b hb hb₀
    ⟨0,show f.natDegree ≠ 0 by omega⟩
  have ht : Good.Balance m n p (F 0) (F 1) (F 2) := by
    apply Good.Balance.of_map A.subtype A.subtype_injective
    rw [hF,hF,hF]
    exact hu.dilation a
  refine ⟨a,F 0,F 1,(F 2).map φ,ha,hF 0,hF 1,ht.map φ,
    (Good.degree_reduce φ (hF 0)).trans df,(Good.degree_reduce φ (hF 1)).trans dg,
    (Good.degree_reduce φ (hF 2)).trans dl,?_,ht.contract_eq φ hp,?_⟩
  · by_contra! h
    have hh : (F i).map φ = 1 := by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hh' := congrArg (fun u => coeff u j) hh
    simp [hx,coeff_one,hj] at hh'
  exact ht.linear_contract φ hp

variable [CharP K p]

theorem Reduction.vanish (h : Reduction m n p d e w v f g l) :
    Good.bracket m n f g = 0 ∧ Good.bracket n 1 g l = 0 := by
  have hp := CharP.cast_eq_zero (K[X]) p
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  exact ⟨he.resolve_right (Good.ne_zero h.l0),hh⟩

theorem Reduction.orders (h : Reduction m n p d e w v f g l) (hw : w < p) (z : K) :
    m*f.rootMultiplicity z % p = n*g.rootMultiplicity z % p ∧
    n*g.rootMultiplicity z % p = l.rootMultiplicity z := by
  obtain ⟨h₁,h₂⟩ := h.vanish
  rw [Good.bracket_eq,GD.theta_eq,mul_eq_zero] at h₁ h₂
  have hfg := Good.orders p m n (Good.ne_zero h.f0) (Good.ne_zero h.g0)
    (by linear_combination sub_eq_zero.mp (h₁.resolve_left X_ne_zero)) z
  have hgl := Good.orders p n 1 (Good.ne_zero h.g0) (Good.ne_zero h.l0)
    (by linear_combination sub_eq_zero.mp (h₂.resolve_left X_ne_zero)) z
  have hl := (order_le_degree l z).trans_lt (h.dl.trans_lt hw)
  rw [one_mul,Nat.mod_eq_of_lt hl] at hgl
  exact ⟨hfg,hgl⟩

end J2.PrimeCorner
