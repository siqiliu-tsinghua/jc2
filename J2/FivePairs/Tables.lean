module

public import J2.FivePairs.Normal
public import J2.FivePairs.Certificate

/-! # Identification of all reciprocal coefficient tables with the local data -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {f g p : K[X]} {u r : K} {σ : ℕ → K}

open Check Certificate

def assignment (p : K[X]) (r u : K) : ℕ → K :=
  fun i => if i = 2 then p.coeff 1 else if i = 3 then p.coeff 2 else if i = 5 then p.coeff 3
    else if i = 7 then r else u

theorem at_power (σ : ℕ → K) {i k j : ℕ} (hp : Nat.Prime i) (he : i^k = j) :
    Check.value σ j = σ i ^ k := by rw [← he,value_pow,value_prime σ hp]

variable [CharP K 17]

theorem Test.reverse (h : Test f g p r) :
    reflect 4 f ∣ C (3*r)*(reflect 3 p)^3+X^7*reflect 2 g := by
  obtain ⟨Q,hQ⟩ := h.cube
  have hq : Q.natDegree ≤ 5 := by
    by_cases hn : Q = 0
    · simp [hn]
    have hd := (natDegree_C_mul_le (3*r) (p^3)).trans (by
      rw [natDegree_pow]; have := h.dp; omega : (p^3).natDegree ≤ 9)
    have hh := natDegree_add_le (C (3*r)*p^3) g
    rw [hQ,natDegree_mul (Good.ne_zero h.f0) hn,h.degrees.1] at hh
    have := h.dg
    omega
  have hg : reflect 9 g = X^7*reflect 2 g := by
    have hv := reflect_mul 1 g (by simp : (1:K[X]).natDegree ≤ 7) h.dg
    rw [one_mul,← map_one C,reflect_C,map_one,one_mul] at hv
    exact hv
  have ht := congrArg (reflect 9) hQ
  rw [reflect_add,hg,reflect_C_mul,show p^3 = p^2*p from pow_succ _ _,
    show 9 = 6+3 by decide,reflect_mul _ _ (by rw [natDegree_pow]; have := h.dp; omega :
      (p^2).natDegree ≤ 6) h.dp,sq,show 6 = 3+3 by decide,reflect_mul _ _ h.dp h.dp,
    show 3+3+3 = 4+5 by decide,reflect_mul _ _ h.df hq] at ht
  exact ⟨_,by rw [pow_succ,sq]; exact ht⟩

omit [CharP K 17] in
theorem first_table (h : Shape f u) (h₀ : f.coeff 0 = 1) (hd : f.natDegree ≤ 4)
    (hs : σ 11 = u) : ModelsCoeffs σ (.table first) (reflect 4 f) := by
  have hu := at_power σ (by decide : Nat.Prime 11) (by decide : 11^2 = (121:ℕ))
  have hv := at_power σ (by decide : Nat.Prime 11) (by decide : 11^3 = (1331:ℕ))
  have hw := at_power σ (by decide : Nat.Prime 11) (by decide : 11^4 = (14641:ℕ))
  have hh : realize σ first = reflect 4 f := by
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (by omega : f.natDegree < 5)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,reflect_add,reflect_C_mul_X_pow]
    simp (disch := decide) only [revAt_le]
    norm_num [realize,first,Finset.sum_range_succ,Series.table,Check.eval,value_one,
      hu,hv,hw,value_prime σ (by decide : Nat.Prime 11),hs,h₀,h.c1,h.c2,h.c3,h.c4]
    ring
  rw [← hh]
  exact ModelsCoeffs.table _ _

omit [CharP K 17] in
theorem second_table (h : Small f g) (hn : g.coeff 2 = 1) (hs : σ 11 = g.coeff 1) :
    ModelsCoeffs σ (.table second) (X^7*reflect 2 g) := by
  have hh : realize σ second = X^7*reflect 2 g := by
    have hd := h.dg
    conv_rhs => rw [g.as_sum_range_C_mul_X_pow' (by omega : g.natDegree < 3)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,reflect_add,reflect_C_mul_X_pow]
    simp (disch := decide) only [revAt_le]
    norm_num [realize,second,Finset.sum_range_succ,Series.table,Check.eval,value_one,
      value_prime σ (by decide : Nat.Prime 11),hs,h.g0,hn]
    ring
  rw [← hh]
  exact ModelsCoeffs.table _ _

omit [CharP K 17] in
theorem third_table (h : Test f g p r) :
    ModelsCoeffs (assignment p r u) (.table third) (reflect 3 p) := by
  have hh : realize (assignment p r u) third = reflect 3 p := by
    have hd := h.dp
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < 4)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,reflect_add,reflect_C_mul_X_pow]
    simp (disch := decide) only [revAt_le]
    norm_num [realize,third,Finset.sum_range_succ,Series.table,Check.eval,value_one,
      value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),assignment,h.p0]
    ring
  rw [← hh]
  exact ModelsCoeffs.table _ _

omit [CharP K 17] in
theorem factor_table (hs : σ 7 = r) : ModelsCoeffs σ (.table Certificate.factor) (C (3*r)) := by
  have hh : realize σ Certificate.factor = C (3*r) := by
    norm_num [realize,Certificate.factor,Finset.sum_range_succ,Series.table,Check.eval,value_one,
      value_prime σ (by decide : Nat.Prime 7),hs]
  rw [← hh]
  exact ModelsCoeffs.table _ _

end J2.FivePairs
