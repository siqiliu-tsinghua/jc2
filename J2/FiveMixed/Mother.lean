module

public import J2.GD.Jet.FreeOrbit
public import J2.Sixteen.Cases
public import J2.Cover.Representatives

/-! # The simple and double fivefold orbits and their common GD jet -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

open scoped Classical
open Opposite

structure Mother (f L : K[X]) (a b : K) : Prop where
  orbits : Orbits f L 5 1
  simple : L.rootMultiplicity a = 1
  double : L.rootMultiplicity b = 2
  an : a ≠ 0
  bn : b ≠ 0
  sep : a ≠ b
  roots : L.roots.toFinset = {a,b}
  factor : L = (X-C a)*(X-C b)^2

omit [CharZero K] in
theorem mother (hf : f.Monic) (h : Orbits f L 5 1) (hl : masses L = [2,1]) :
    ∃ a b, Mother f L a b := by
  obtain ⟨a,ha,ea⟩ := (masses_mem L).mp (show 1 ∈ masses L by simp [hl])
  obtain ⟨b,hb,eb⟩ := (masses_mem L).mp (show 2 ∈ masses L by simp [hl])
  have sep : a ≠ b := by rintro rfl; omega
  have hr : L.roots.toFinset = {a,b} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) ?_
    have hm : L.roots.toFinset.card = 2 := by
      simpa [masses] using (show (masses L).length = 2 by rw [hl]; rfl)
    simp [hm,sep]
  have hm : L.Monic := by
    rw [Monic,h.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand h.pp] at hf
    exact hf
  refine ⟨a,b,h,?_,?_,?_,?_,sep,hr,?_⟩
  · omega
  · omega
  · rintro rfl; exact h.nz ((mem_roots h.ne).mp (Multiset.mem_toFinset.mp ha))
  · rintro rfl; exact h.nz ((mem_roots h.ne).mp (Multiset.mem_toFinset.mp hb))
  have he := (IsAlgClosed.splits L).eq_prod_roots_of_monic hm
  rw [Finset.prod_multiset_map_count,hr,Finset.prod_pair sep,count_roots,count_roots,
    show L.rootMultiplicity a = 1 by omega,show L.rootMultiplicity b = 2 by omega,pow_one] at he
  exact he

namespace Mother
variable (h : Mother f L a b)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem poly : f = X*(X^5-C a)*(X^5-C b)^2 := by
  rw [h.orbits.split,h.factor,pow_one,map_mul,map_pow,map_sub,map_sub,expand_X,
    expand_C,expand_C,mul_assoc]

omit [IsAlgClosed K] [CharZero K] in
theorem radical : rad L = (X-C a)*(X-C b) := by
  rw [rad,h.roots,Finset.prod_pair h.sep]

def rev (a : K) := 1-C a*X

omit h [IsAlgClosed K] [CharZero K] in
theorem linear (a : K) : (X-C a).reverse = rev a := by
  rw [sub_eq_add_neg,← map_neg,Polynomial.reverse_add_C,Polynomial.natDegree_X,pow_one,
    map_neg,rev,show (X:K[X]).reverse = 1 by rw [reverse,natDegree_X,reflect_one_X]]
  ring

theorem jet (hc : Clock 14 4 f S 1) :
    ∃ T, Jet 2 4 11 (rev a^5*rev b^12) T ∧ T.natDegree ≤ 9 := by
  have hm : L.Monic := h.factor.symm ▸ ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow _))
  have hd : L.natDegree = 3 := by
    rw [h.factor,(monic_X_sub_C _).natDegree_mul ((monic_X_sub_C _).pow _),
      natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C]
  have hr : (rad L).natDegree = 2 := by
    rw [h.radical,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have he : L.reverse^14 = (rad L).reverse^4*(rev a^5*rev b^12)^2 := by
    rw [h.radical,h.factor,pow_two (X-C b),reverse_mul_of_domain,reverse_mul_of_domain,
      reverse_mul_of_domain,linear,linear]
    ring
  obtain ⟨T,ht,hd'⟩ := h.orbits.radical_jet hc (by decide) (by omega) hm (k := 11)
    (by decide) (by rw [h.orbits.total,hd]) (by simp [rev]) he
  exact ⟨T,ht,by omega⟩

end Mother

end J2.FiveMixed
