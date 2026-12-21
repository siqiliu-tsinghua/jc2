module

public import J2.ThreeNinetyOne.Eleven.MixedRelation

/-! # The 98th coefficient in the mixed case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Mixed
open Polynomial Good
local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharP K 7] {a b c : K}
    {f g l r t : K[X]}

omit [CharP K 7] in
theorem low_seven (a b c : K) :
    (L a^4*L b^2*L c^5).coeff 7 = high a b c := by
  have hm (f g : K[X]) (n : ℕ) :
      (f*g).coeff n = ∑ i ∈ Finset.range (n+1), f.coeff i*g.coeff (n-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i*g.coeff j)]
  rw [hm]
  simp only [hm,Finset.sum_range_succ,Finset.sum_range_zero,lin_coeff]
  norm_num [Nat.choose,high]
  ring

omit [CharP K 7] in
theorem full_degree (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (L a^4*L b^4*L c^5).natDegree = 13 := by
  have hl {x : K} (hx : x ≠ 0) : (L x).natDegree = 1 :=
    le_antisymm (by unfold linear; compute_degree) (le_natDegree_of_ne_zero
      (by simpa only [pow_one] using
        (show (L x^1).coeff 1 ≠ 0 by rw [lin_coeff]; simpa using hx)))
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _))
      (pow_ne_zero _ (linear_ne _))) (pow_ne_zero _ (linear_ne _)),
    natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (linear_ne _)),
    natDegree_pow,natDegree_pow,natDegree_pow,hl ha,hl hb,hl hc]

theorem high_zero (h : Model f g l) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : a ≠ b) (hf : f = L a^13*L b^3*L c^4) (hg : g = L a^4*L b^16*L c^5) :
    high a b c = 0 := by
  let r := L a^4*L b^2*L c^5
  let t := L a^4*L b^4*L c^5
  have dr : r.natDegree ≤ 11 := by unfold r linear; compute_degree
  have dt : t.natDegree = 13 := full_degree ha hb hc
  have ds : (contract 7 r).natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_contract (by decide)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have he : (contract 7 (r*t^7)).coeff 14 = 0 := by
    have hx := contract_mixed h hn hf hg
    rw [show L a^32*L b^30*L c^40 = r*t^7 by unfold r t; ring] at hx
    have hh := congrArg (fun p : K[X] => p.coeff 2) hx
    rw [coeff_contract (by decide),twist,coeff_map,coeff_eq_zero_of_natDegree_lt
      (show (L c).natDegree < 2 from (show (L c).natDegree ≤ 1 by
        unfold linear; compute_degree).trans_lt (by decide)),map_zero] at hh
    rw [coeff_contract (by decide)]
    exact hh
  rw [Good.contract_mul_power (by decide : 7 ≠ 0),
    coeff_mul_add_eq_of_natDegree_le ds ((natDegree_map_le).trans dt.le),
    coeff_contract (by decide),coeff_map,← dt,coeff_natDegree] at he
  have ht : t ≠ 0 := ne_zero_of_natDegree_gt (show 0 < t.natDegree by omega)
  rw [← low_seven]
  exact (mul_eq_zero.mp he).resolve_right
    ((map_ne_zero_iff _ (frobenius K 7).injective).mpr (leadingCoeff_ne_zero.mpr ht))

end J2.ThreeNinetyOne.Eleven.Mixed
