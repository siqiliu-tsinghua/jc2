module

public import J2.Orbit360.Small

/-! # The unique positive fibre for an octic with simple roots -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {x' y' : K → O}

theorem Pure.count (hf : Pure f) (hn : f ≠ 0) (s : Finset K) :
    (∑ i ∈ s, f.rootMultiplicity i) = (s ∩ f.roots.toFinset).card := by
  have he : s ∩ f.roots.toFinset = s.filter (· ∈ f.roots.toFinset) := by ext; simp
  rw [he,Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hf i
  split <;> rename_i hi <;> rw [GD.root_mem hn] at hi <;> omega

theorem Pure.shape [IsAlgClosed K] (hf : Pure f) (hm : f.Monic) (hd : f.natDegree = 8) :
    f.roots.toFinset.card = 8 ∧ f = sites f.roots.toFinset id := by
  constructor
  · have hh := hf.count hm.ne_zero f.roots.toFinset
    rwa [GD.degree_sum,Finset.inter_self,hd,eq_comm] at hh
  have he := (IsAlgClosed.splits f).eq_prod_roots_of_monic hm
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  exact he.trans (Finset.prod_congr rfl fun i hi => by
    rw [le_antisymm (hf i) ((GD.root_mem hm.ne_zero).mp hi),pow_one]; rfl)

theorem shell (hu : U ⊆ S) (hc : S.card = U.card+1) : ∃ i, i ∉ U ∧ S = insert i U := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (show (S \ U).card = 1 by rw [Finset.card_sdiff_of_subset hu,hc]; omega)
  have hn := Finset.mem_sdiff.mp (show i ∈ S \ U by simp [hi])
  exact ⟨i,hn.2,by simpa [hi] using (Finset.sdiff_union_of_subset hu).symm⟩

theorem Pure.partition (hf : Pure f) (hn : f ≠ 0) (hd : f.roots.toFinset.card = 8)
    (hw : 19 ∣ ∑ i ∈ t, weight f i) (hp : 0 < ∑ i ∈ t, weight f i) :
    ∃ (u : Finset K) (j k : K), u.card = 7 ∧ j ∉ u ∧ k ∉ u ∧
      t = insert j u ∧ f.roots.toFinset = insert k u ∧ k ∉ t ∧
      (∀ i ∈ u, weight f i = 3) ∧ weight f j = -2 := by
  rw [weight_sum,hf.count hn] at hw hp
  let u := t ∩ f.roots.toFinset
  have hu : u ⊆ t := Finset.inter_subset_left
  have hv : u ⊆ f.roots.toFinset := Finset.inter_subset_right
  have := Finset.card_le_card hu
  have := Finset.card_le_card hv
  change 19 ∣ 5*(u.card : ℤ)-2*t.card at hw
  change 0 < 5*(u.card : ℤ)-2*t.card at hp
  have hc : u.card = 7 := by omega
  obtain ⟨j,hj,ht⟩ := shell hu (by omega)
  obtain ⟨k,hk,hr⟩ := shell hv (by omega)
  have hh : j ∉ f.roots.toFinset := fun he =>
    hj (Finset.mem_inter.mpr ⟨by rw [ht]; exact Finset.mem_insert_self ..,he⟩)
  refine ⟨u,j,k,hc,hj,hk,ht,hr,fun h => hk (Finset.mem_inter.mpr
    ⟨h,by rw [hr]; exact Finset.mem_insert_self ..⟩),?_,?_⟩
  · intro i hi
    rw [weight,le_antisymm (hf i) ((GD.root_mem hn).mp (hv hi))]
    decide
  rw [GD.root_mem hn] at hh
  unfold weight
  omega

end J2.Orbit360
