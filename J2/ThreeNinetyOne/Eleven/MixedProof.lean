module

import J2.ThreeNinetyOne.Eleven.MixedData
public import J2.ThreeNinetyOne.Eleven.Contract

/-! # The high coefficient and the two residues cannot vanish together -/

@[expose] public section
namespace J2.ThreeNinetyOne.Eleven.Mixed
open Check

variable {K : Type*} [Field K] [CharP K 7] {a b c : K}

/-- Coefficient 7 of the product of linear factors with multiplicities 4,2,5. -/
def high (a b c : K) :=
  5*a^4*b^2*c + 40*a^3*b^2*c^2 + 60*a^2*b^2*c^3 +
  20*a^4*b*c^2 + 20*a*b^2*c^4 + 80*a^3*b*c^3 + b^2*c^5 +
  60*a^2*b*c^4 + 10*a^4*c^3 + 8*a*b*c^5 + 20*a^3*c^4 + 6*a^2*c^5

theorem obstruction (hh : high a 1 c = 0)
    (hp : 2*c^7-a^7-1-a^4+a^4*c^7 = 0)
    (hq : c^4-a^7*c^4-a^4+a^4*c^7 = 0) : False := by
  let σ : ℕ → K := fun i => if i = 2 then a else c
  have ha : value σ 2 = a := value_prime σ (by decide : Nat.Prime 2)
  have hc : value σ 3 = c := value_prime σ (by decide : Nat.Prime 3)
  have hs : Zeroes σ equations := by
    simp only [Zeroes,equations,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      eval,value_mul,value_pow,ha,hc]
    unfold high at hh
    push_cast
    exact ⟨by linear_combination hh,by linear_combination hp,by linear_combination hq,fun _ => trivial⟩
  exact one_ne_zero ((value_one σ).symm.trans (hs.modPower checked))

theorem exclude (hb : b ≠ 0) (hh : high a b c = 0)
    (hp : b^4*(2*c-a-b)^7 = a^4*(b-c)^7)
    (hq : c^4*(b-a)^7 = a^4*(b-c)^7) : False := by
  have hp' : 2*(c/b)^7-(a/b)^7-1-(a/b)^4+(a/b)^4*(c/b)^7 = 0 := by
    have hz : (2*c-a-b)^7 = 2*c^7-a^7-b^7 := by
      rw [sub_pow_char _ _ (p:=7),sub_pow_char _ _ (p:=7),mul_pow]
      have h₂ : (2:K)^7 = 2 := by
        simpa only [map_ofNat] using (show (2:K)^7 = frobenius K 7 (2:K) from rfl)
      rw [h₂]
    rw [hz,sub_pow_char _ _ (p:=7)] at hp
    field_simp
    linear_combination hp
  refine obstruction (a:=a/b) (c:=c/b) ?_ hp' ?_
  · unfold high at hh ⊢
    field_simp
    linear_combination hh
  · rw [sub_pow_char _ _ (p:=7),sub_pow_char _ _ (p:=7)] at hq
    field_simp
    linear_combination hq

end J2.ThreeNinetyOne.Eleven.Mixed
