module

public import J2.ThreeNinetyOne.Eleven.Pure
public import J2.Good.Specialize
import J2.Cover.Orbit

/-! # The possible pairs of multiplicities after contraction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

structure Model (f g l : K[X]) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  l0 : l.coeff 0 = 1
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  dl : l.natDegree ≤ 61
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  eqn : ∃ c : K, f^5-g^4 = l*(C c*X^49)
  rel : Relation f g l

namespace Model
variable (h : Model f g l)
include h

theorem nonconstant : f ≠ 1 ∨ g ≠ 1 := by
  by_contra! h₀
  obtain ⟨rfl,rfl⟩ := h₀
  obtain ⟨hr,he⟩ := h.rel
  simp only [one_pow,mul_one,twist,Polynomial.map_one] at hr he
  let W := contract 49 l
  have hd := congrArg natDegree hr
  rw [natDegree_expand] at hd
  have h₁ : W.coeff 1 = 0 := by
    have ht := congrArg (fun p : K[X] => p.coeff 1) he
    simp only [derivative_one,mul_zero,zero_mul,sub_zero,coeff_add,euler_coeff,Nat.cast_one,
      one_mul] at ht
    conv_rhs at ht => rw [coeff_contract (by decide),coeff_one,ite_eq_right (by decide)]
    apply mul_left_cancel₀ (Good.natCast_nonzero (K := K) (p := 7)
      (by decide : 0 < 2) (by decide))
    rw [Nat.cast_ofNat,mul_zero]
    exact (two_mul _).trans ht
  have hw : W = 1 := by
    ext i
    rcases i with _|_|i
    · rw [contract_zero h.l0,coeff_one_zero]
    · rw [h₁,coeff_one,ite_eq_right (by decide)]
    have hl : W.natDegree ≤ 1 := by unfold W; have := h.dl; omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < i+2),coeff_one,ite_eq_right (by omega)]
  have hl : l = 1 := hr.symm.trans (by rw [show contract 49 l = 1 from hw,map_one])
  exact h.active.elim (· rfl) (fun hn => hn.elim (· rfl) (· hl))

theorem divisible (x : K) :
    49 ∣ 5*f.rootMultiplicity x + 45*g.rootMultiplicity x := by
  obtain ⟨a,ha⟩ := h.eqn
  let U := twist g + contract 49 (l*g^45)*(C a*X)
  have hu : expand K 49 U = f^5*g^45 := by
    unfold U
    rw [map_add,power,map_mul,h.rel.1,map_mul,expand_C,expand_X]
    linear_combination -g^45*ha
  have hn := mul_ne_zero (pow_ne_zero 5 (ne_zero h.f0)) (pow_ne_zero 45 (ne_zero h.g0))
  have hw : twist (f^5*g^45) = U^49 := by
    rw [← hu,twist,map_expand]
    exact power U
  have hv : 49 ∣ (f^5*g^45).rootMultiplicity x := by
    have ho : (twist (f^5*g^45)).rootMultiplicity (x^49) =
        (f^5*g^45).rootMultiplicity x := by
      exact (eq_rootMultiplicity_map (iterateFrobenius K 7 2).injective x).symm
    rw [← ho,hw,order_pow (show U ≠ 0 by intro hz; rw [hz,map_zero] at hu; exact hn hu.symm)]
    exact dvd_mul_right _ _
  rw [rootMultiplicity_mul hn,order_pow (ne_zero h.f0),order_pow (ne_zero h.g0)] at hv
  exact hv

end Model

omit [CharP K 7] in
theorem pack [IsAlgClosed K] {F G : K[X]}
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hF : F.coeff 0 = 1) (hG : G.coeff 0 = 1)
    (ho : ∀ x : K, F.rootMultiplicity x ≤ f.rootMultiplicity x ∧
      5*f.rootMultiplicity x+4*G.rootMultiplicity x = 4*g.rootMultiplicity x+5*F.rootMultiplicity x) :
    ∃ t : K[X], t.coeff 0 = 1 ∧ f = F*t^4 ∧ g = G*t^5 := by
  obtain ⟨t,ht,he⟩ := power_quotient hf hF 4 (fun x => by
    have := ho x
    exact ⟨(f.rootMultiplicity x-F.rootMultiplicity x)/4,by omega⟩)
  refine ⟨_,ht,he,orders_eq hg (unit_origin_mul hG (unit_origin_pow ht _)) ?_⟩
  intro x
  obtain ⟨_,hx⟩ := ho x
  rw [he,rootMultiplicity_mul (mul_ne_zero (ne_zero hF) (pow_ne_zero _ (ne_zero ht))),
    order_pow (ne_zero ht)] at hx
  rw [rootMultiplicity_mul (mul_ne_zero (ne_zero hG) (pow_ne_zero _ (ne_zero ht))),
    order_pow (ne_zero ht)]
  omega

namespace Model
variable (h : Model f g l)
include h

theorem unbalanced [IsAlgClosed K] : ∃ x : K, 5*f.rootMultiplicity x ≠ 4*g.rootMultiplicity x := by
  by_contra! he
  obtain ⟨t,ht,hf,hg⟩ := pack h.f0 h.g0 (F := 1) (G := 1) coeff_one_zero coeff_one_zero
    (by intro x; rw [show (1:K[X]).rootMultiplicity x = 0 from
      rootMultiplicity_eq_zero (by simp [IsRoot])]; simp [he x])
  rw [one_mul] at hf hg
  subst f g
  have hd := h.df
  rw [natDegree_pow] at hd
  have hh := pure ht h.l0 (by omega) h.rel
  simpa only [hh,one_pow,ne_eq,not_true_eq_false,or_self] using h.nonconstant

theorem pos (x : K) (hp : 4*g.rootMultiplicity x < 5*f.rootMultiplicity x) :
    x ≠ 0 ∧ 13 ≤ f.rootMultiplicity x ∧
    (5*f.rootMultiplicity x = 49+4*g.rootMultiplicity x ∨
      (f.rootMultiplicity x = 22 ∧ g.rootMultiplicity x = 3)) := by
  have hv : x ≠ 0 := by
    rintro rfl
    have hz : f.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero
      (by rw [IsRoot,← coeff_zero_eq_eval_zero,h.f0]; exact one_ne_zero)
    omega
  have := h.divisible x
  have := (order_le_degree f x).trans h.df
  exact ⟨hv,by omega,by omega⟩

theorem neg (x : K) (hp : 5*f.rootMultiplicity x < 4*g.rootMultiplicity x) :
    x ≠ 0 ∧ 16 ≤ g.rootMultiplicity x ∧
    (4*g.rootMultiplicity x = 49+5*f.rootMultiplicity x ∨
      (f.rootMultiplicity x = 2 ∧ g.rootMultiplicity x = 27)) := by
  have hv : x ≠ 0 := by
    rintro rfl
    have hz : g.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero
      (by rw [IsRoot,← coeff_zero_eq_eval_zero,h.g0]; exact one_ne_zero)
    omega
  have := h.divisible x
  have := (order_le_degree g x).trans h.dg
  exact ⟨hv,by omega,by omega⟩

end Model

end J2.ThreeNinetyOne.Eleven
