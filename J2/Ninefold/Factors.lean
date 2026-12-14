module

public import J2.Ninefold.Corner

/-! # The twenty-three positions of the reversed bracket and their signed weights -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD ClockReduction

open scoped Classical

variable {K : Type*} [Field K] {f g u P Q : Polynomial K} {L : K}
    {i j k n : ℕ}

def factors {R ι : Type*} [CommRing R] (s : Finset ι) (x : ι → R) (m : ι → ℕ) :=
  ∏ i ∈ s, (1-C (x i)*X)^m i

theorem factors_zero {R ι : Type*} [CommRing R] (s : Finset ι) (x : ι → R) (m : ι → ℕ) :
    (factors s x m).eval 0 = 1 := by simp [factors,eval_prod]

theorem factors_map {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Finset ι) (x : ι → R) (m : ι → ℕ) :
    (factors s x m).map φ = factors s (φ ∘ x) m := by simp [factors,Polynomial.map_prod]

theorem reverse_factors {ι : Type*} (s : Finset ι) (x : ι → K) (m : ι → ℕ) :
    (∏ i ∈ s, (X-C (x i))^m i).reverse = factors s x m := by
  induction s using Finset.induction_on with
  | empty => simpa [factors] using reverse_C (1:K)
  | @insert i s hi ih =>
    have he : (X-C (x i)).reverse = 1-C (x i)*X := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
    rw [Finset.prod_insert hi,reverse_mul_of_domain,reverse_pow,he,ih]
    simp [factors,hi]

theorem factorization [IsAlgClosed K] {s : Finset K} (hp : P.Monic)
    (hs : P.roots.toFinset ⊆ s) :
    (∑ a ∈ s, P.rootMultiplicity a) = P.natDegree ∧
    P.reverse = factors s id (fun a => P.rootMultiplicity a) := by
  have ht (a : K) (hn : a ∉ P.roots.toFinset) : P.rootMultiplicity a = 0 :=
    Nat.eq_zero_of_not_pos (mt (root_mem hp.ne_zero).mpr hn)
  constructor
  · rw [← degree_sum,Finset.sum_subset hs (fun a _ hn => ht a hn)]
  have he := (IsAlgClosed.splits P).eq_prod_roots_of_monic hp
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  rw [Finset.prod_subset hs (fun a _ hn => by rw [ht a hn,pow_zero])] at he
  conv_lhs => rw [he]
  exact reverse_factors s id _

def weight {ι : Type*} (m n : ι → ℕ) (o i : ι) : ℤ :=
  2*(n i:ℤ)-3*(m i:ℤ)+if i = o then 1 else 0

theorem Pair.position (h : Pair P Q L) {a : K} (ha : (X*P*Q).IsRoot a) :
    (X*P*Q).rootMultiplicity a = 1 ∧
      (weight (fun i => P.rootMultiplicity i) (fun i => Q.rootMultiplicity i) 0 a : K)*
        (derivative (X*P*Q)).eval a = L := by
  have he := congrArg (eval a) h.eqn
  norm_num [GD.radial,map_ofNat] at he
  have hd : (derivative (X*P*Q)).eval a =
      (P.eval a+a*(derivative P).eval a)*Q.eval a+a*P.eval a*(derivative Q).eval a := by
    simp [derivative_mul]
  suffices ht : (weight (fun i => P.rootMultiplicity i) (fun i => Q.rootMultiplicity i) 0 a : K)*
      (derivative (X*P*Q)).eval a = L from
    ⟨simple_order ha.eq_zero (right_ne_zero_of_mul (ht.trans_ne h.nz)),ht⟩
  rw [hd,weight]
  by_cases hz : a = 0
  · subst a
    simp at he
    have hu := mul_ne_zero_iff.mp (he.trans_ne h.nz)
    simp [rootMultiplicity_eq_zero hu.1,rootMultiplicity_eq_zero hu.2,he]
  rw [ite_eq_right hz]
  have hn := ha.eq_zero
  simp only [eval_mul,eval_X,mul_eq_zero,hz,false_or] at hn
  rcases hn with hp|hq
  · rw [hp] at he ⊢
    simp at he
    have ht := mul_ne_zero_iff.mp (neg_ne_zero.mp (he.trans_ne h.nz))
    have hu := right_ne_zero_of_mul (right_ne_zero_of_mul ht.1)
    rw [rootMultiplicity_eq_zero ht.2,simple_order hp hu]
    push_cast
    linear_combination he
  rw [hq] at he ⊢
  simp at he
  have ht := mul_ne_zero_iff.mp (he.trans_ne h.nz)
  have hu := right_ne_zero_of_mul ht.1
  rw [rootMultiplicity_eq_zero hu,simple_order hq (right_ne_zero_of_mul ht.2)]
  push_cast
  linear_combination he

theorem Corner.positions [IsAlgClosed K] (h : Corner f g L) :
    ∃ (s : Finset K) (m n : K → ℕ), 0 ∈ s ∧ s.card = 23 ∧
      (∑ i ∈ s, m i) = 9 ∧ (∑ i ∈ s, n i) = 13 ∧
      f = factors s id m ∧ g = factors s id n ∧
      Signed s id (weight m n 0) L (C 1) := by
  obtain ⟨P,Q,t,hf,hg⟩ := h.pair
  let S := X*P*Q
  let s := S.roots.toFinset
  have hm : S.Monic := (monic_X.mul t.left).mul t.right
  have hi (i : K) : i ∈ s ↔ S.IsRoot i := by simp [s,mem_roots hm.ne_zero]
  have hp : P.roots.toFinset ⊆ s := by
    intro a ha
    rw [hi]
    simp [S,IsRoot,((mem_roots t.left.ne_zero).mp (Multiset.mem_toFinset.mp ha)).eq_zero]
  have hq : Q.roots.toFinset ⊆ s := by
    intro a ha
    rw [hi]
    simp [S,IsRoot,((mem_roots t.right.ne_zero).mp (Multiset.mem_toFinset.mp ha)).eq_zero]
  have hs : S = sites s id := by
    have he := (IsAlgClosed.splits S).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count] at he
    simp only [count_roots] at he
    rw [he]
    apply Finset.prod_congr rfl
    intro i ht
    rw [show S.rootMultiplicity i = 1 from (t.position ((hi i).mp ht)).1,pow_one]
    rfl
  obtain ⟨ha,hb⟩ := factorization t.left hp
  obtain ⟨hc,hd⟩ := factorization t.right hq
  refine ⟨s,_,_,(hi 0).mpr (by simp [S]),?_,ha.trans t.first,hc.trans t.second,
    hf.symm.trans hb,hg.symm.trans hd,?_⟩
  · rw [← sites_degree s id,← hs,show S = _ from rfl,
      natDegree_mul (monic_X.mul t.left).ne_zero t.right.ne_zero,
      natDegree_mul X_ne_zero t.left.ne_zero,natDegree_X,t.first,t.second]
  intro i ht
  rw [eval_C,mul_one,← sites_derivative id ht,← hs]
  exact (t.position ((hi i).mp ht)).2

end J2.Ninefold
