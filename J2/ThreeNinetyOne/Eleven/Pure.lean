module

public import J2.ThreeNinetyOne.Eleven.Contract
public import J2.Good.Survival

/-! # Ruling out a common power after reduction at seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

omit [CharP K 7] in
theorem contract_zero (hf : f.coeff 0 = 1) :
    (contract 49 f).coeff 0 = 1 := by
  rw [coeff_contract (by decide),zero_mul,hf]

theorem twist_zero (hf : f.coeff 0 = 1) : (twist f).coeff 0 = 1 := by
  rw [twist,coeff_map,hf,map_one]

theorem twist_order (x : K) (i : ℕ) :
    (X-C x) ^ i ∣ twist f ↔ (X^49-C x)^i ∣ f^49 := by
  constructor
  · rintro ⟨u,hu⟩
    use expand K 49 u
    rw [← power f,hu,map_mul,map_pow,map_sub,expand_X,expand_C]
  rintro ⟨u,hu⟩
  have he : expand K 49 (twist f) = u * expand K 49 ((X-C x)^i) := by
    rw [power f,hu,map_pow,map_sub,expand_X,expand_C,mul_comm]
  apply_fun contract 49 at he
  rw [contract_expand 49 (by decide),contract_mul_expand (by decide),mul_comm] at he
  exact ⟨_,he⟩

theorem contract_factor (x : K) (j d : ℕ) (hr : (X-C x)^i ∣ twist f)
    (hh : j*49 ≤ i*d) : (X-C x)^j ∣ contract 49 (f^d) := by
  have ht : (expand K 49 ((X-C x)^j))^49 ∣ (f^d)^49 := by
    rw [map_pow,← pow_mul,pow_right_comm f]
    apply (pow_dvd_pow (expand K 49 (X-C x)) hh).trans
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    obtain ⟨u,hu⟩ := hr
    exact ⟨expand K 49 u,by rw [← power f,hu,map_mul,map_pow]⟩
  obtain ⟨v,hv⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 49 ≠ 0)).mp ht
  rw [hv,mul_comm,contract_mul_expand (by decide)]
  exact dvd_mul_left _ _

theorem no_simple {T W A : K[X]} (ht : T.coeff 0 = 1) (hw : W.coeff 0 = 1)
    (he : (W+X*derivative W)*T-X*derivative T*W = A*T)
    (x : K) (hl : T.rootMultiplicity x ≤ W.rootMultiplicity x+2)
    (ha : (X-C x)^(T.rootMultiplicity x-1) ∣ A) :
    T.rootMultiplicity x ≤ W.rootMultiplicity x := by
  by_contra! hh
  have h₀ : x ≠ 0 := by
    intro hz
    have h₀ : T.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero
      (by rw [IsRoot,← coeff_zero_eq_eval_zero,ht]; exact one_ne_zero)
    rw [hz,h₀] at hh
    omega
  have h₁ : bracket 1 1 T W = T*(W-A) := by
    rw [bracket,Nat.cast_one]
    linear_combination -he
  have hs := bracket_order (ne_zero ht) (ne_zero hw) h₀ (n := 1) (by
    rw [h₁,pow_add]
    exact mul_dvd_mul (pow_rootMultiplicity_dvd _ _) (dvd_sub (pow_rootMultiplicity_dvd _ _)
      ((pow_dvd_pow _ (by omega : W.rootMultiplicity x ≤ T.rootMultiplicity x-1)).trans ha)))
  rw [Nat.cast_one,one_mul] at hs
  have h₂ := (CharP.natCast_eq_natCast K 7).mp hs
  unfold Nat.ModEq at h₂
  omega

theorem pure [IsAlgClosed K] (hf : f.coeff 0 = 1) (hl : l.coeff 0 = 1)
    (hd : f.natDegree ≤ 5) (hr : Relation (f^4) (f^5) l) : f = 1 := by
  let T := twist (f^5)
  let W := contract 49 (l*(f^5)^45)
  let A := contract 49 (f^236)
  have ht : T.coeff 0 = 1 := twist_zero (unit_origin_pow hf _)
  have hw : W.coeff 0 = 1 := contract_zero (unit_origin_mul hl (unit_origin_pow (unit_origin_pow hf _) _))
  have ha : A.coeff 0 = 1 := contract_zero (unit_origin_pow hf _)
  obtain ⟨hex,he⟩ := hr
  rw [show (f^4)^4*(f^5)^44 = f^236 by ring] at he
  change (W+X*derivative W)*T-X*derivative T*W = A*T at he
  have hm : T^45 ∣ W^49 := by
    refine ⟨twist l,?_⟩
    have hu := congrArg (Polynomial.map (iterateFrobenius K 7 2)) hex
    rw [Polynomial.map_mul,Polynomial.map_pow,map_expand] at hu
    rw [mul_comm]
    exact (power W).symm.trans hu
  have hdiv : T ∣ W := by
    rw [(IsAlgClosed.splits T).dvd_iff_roots_le_roots (ne_zero ht) (ne_zero hw)]
    classical
    apply Multiset.le_iff_count.mpr
    intro x
    rw [count_roots,count_roots]
    have h₀ : (twist f).rootMultiplicity x ≤ 5 :=
      (order_le_degree _ _).trans (by rw [twist,natDegree_map]; exact hd)
    have ht' : T.rootMultiplicity x = 5*(twist f).rootMultiplicity x := by
      unfold T
      rw [twist,Polynomial.map_pow,order_pow (ne_zero (twist_zero hf))]
    apply no_simple ht hw he
    · have hn : 45*T.rootMultiplicity x ≤ 49*W.rootMultiplicity x := by
        rw [← order_pow (ne_zero ht),← order_pow (ne_zero hw),
          le_rootMultiplicity_iff (pow_ne_zero 49 (ne_zero hw))]
        exact (pow_rootMultiplicity_dvd _ _).trans hm
      omega
    exact contract_factor (i := (twist f).rootMultiplicity x) x _ 236
      (pow_rootMultiplicity_dvd (twist f) x) (by omega)
  have hb : T ∣ A := by
    obtain ⟨u,hu⟩ := hdiv
    rw [hu,derivative_mul] at he
    refine ⟨u+X*derivative u,?_⟩
    apply mul_right_cancel₀ (ne_zero ht)
    linear_combination -he
  have h₁ := natDegree_le_of_dvd hb (ne_zero ha)
  have h₂ : A.natDegree*49 ≤ (f^236).natDegree := by
    by_contra! h
    have := leadingCoeff_ne_zero.mpr (ne_zero ha)
    rw [← coeff_natDegree] at this
    exact this (by unfold A; rw [coeff_contract (by decide),coeff_eq_zero_of_natDegree_lt h])
  rw [natDegree_pow] at h₂
  rw [show T = (f^5).map (iterateFrobenius K 7 2) from rfl,natDegree_map,natDegree_pow] at h₁
  rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0),hf,map_one]

end J2.ThreeNinetyOne.Eleven
