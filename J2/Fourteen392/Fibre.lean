module

public import J2.Fourteen392.Trace
public import J2.Orbit360.PureFibre

/-! # The positive fibre of a simple column at 29 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {x' y' : K → O}

theorem Twelve.setup [CharZero K] [IsAlgClosed K] (h : Twelve P Q f J)
    (hl : ∀ z, f.rootMultiplicity z ≤ 4) (O : ValuationSubring K) :
    ∃ (S : Finset K) (x : K → O) (r t : K) (c : O),
      f.roots.toFinset ⊆ S ∧ t ≠ 0 ∧
      (∀ i ∈ S, i = r+t*O.subtype (x i)) ∧ Configuration S x (weight f) c 29 ∧
      (∑ i ∈ S, weight f i) = 0 := by
  obtain ⟨A,hA⟩ := h.clock
  have hd : 1 < A.natDegree := by
    have hu := (Finset.card_le_card hA.support).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
    have ht := Finset.sum_le_card_nsmul f.roots.toFinset (fun z => f.rootMultiplicity z) 4
      (fun z _ => hl z)
    rw [GD.degree_sum,h.degree,smul_eq_mul] at ht
    omega
  obtain ⟨S,c,hc,he,hs,ht,_,hv⟩ := clock_input hA h.monic (by rw [h.degree]; decide) hd
  rw [h.degree] at he ht
  have h₀ : S.card = 29+1 := by omega
  have hw : ∀ i ∈ S, (weight f i).natAbs < 29 := by
    intro i _
    have := hl i
    unfold weight
    omega
  have hv' : Signed S id (weight f) c (C 1) := by norm_num [weight] at hv ⊢; exact hv
  obtain ⟨x,r,t,b,hn,hx,hg⟩ := configuration O hv' hc (by decide) h₀ hw
  exact ⟨S,x,r,t,b,hs,hn,hx,hg,by rw [weight_sum,ht,h₀]; decide⟩

theorem simple_shape [IsAlgClosed K] (hf : Pure f) (hm : f.Monic) (hd : f.natDegree = 12) :
    f.roots.toFinset.card = 12 ∧ f = sites f.roots.toFinset id := by
  constructor
  · have hh := hf.count hm.ne_zero f.roots.toFinset
    rwa [GD.degree_sum,Finset.inter_self,hd,eq_comm] at hh
  have he := (IsAlgClosed.splits f).eq_prod_roots_of_monic hm
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  exact he.trans (Finset.prod_congr rfl fun i hi => by
    rw [le_antisymm (hf i) ((GD.root_mem hm.ne_zero).mp hi),pow_one]; rfl)

theorem simple_partition (hf : Pure f) (hn : f ≠ 0) (hd : f.roots.toFinset.card = 12)
    (hw : 29 ∣ ∑ i ∈ t, weight f i) (hp : 0 < ∑ i ∈ t, weight f i) :
    ∃ (u : Finset K) (j l k : K), u.card = 11 ∧ j ∉ insert l u ∧ l ∉ u ∧ k ∉ u ∧
      t = insert j (insert l u) ∧ f.roots.toFinset = insert k u ∧ k ∉ t ∧
      (∀ i ∈ u, weight f i = 3) ∧ weight f j = -2 ∧ weight f l = -2 := by
  rw [weight_sum,hf.count hn] at hw hp
  let u := t ∩ f.roots.toFinset
  have hu : u ⊆ t := Finset.inter_subset_left
  have hv : u ⊆ f.roots.toFinset := Finset.inter_subset_right
  have := Finset.card_le_card hu
  have := Finset.card_le_card hv
  change 29 ∣ 5*(u.card : ℤ)-2*t.card at hw
  change 0 < 5*(u.card : ℤ)-2*t.card at hp
  have hw' : 5*(u.card : ℤ)-2*t.card = 29 := by
    obtain ⟨m,hm⟩ := hw
    have : m = 1 := by omega
    omega
  clear hw
  have hc : u.card = 11 := by omega
  obtain ⟨l,hlt,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (show u.card < t.card by omega)
  obtain ⟨j,hj,ht⟩ := shell (Finset.insert_subset hlt hu)
    (by rw [Finset.card_insert_of_notMem hl]; omega)
  obtain ⟨k,hk,hr⟩ := shell hv (by omega)
  have hh (i : K) (hi : i ∈ t) (hi' : i ∉ u) : weight f i = -2 := by
    have he : i ∉ f.roots.toFinset := fun h => hi' (Finset.mem_inter.mpr ⟨hi,h⟩)
    rw [GD.root_mem hn] at he
    unfold weight
    omega
  refine ⟨u,j,l,k,hc,hj,hl,hk,ht,hr,fun h => hk (Finset.mem_inter.mpr
    ⟨h,by rw [hr]; exact Finset.mem_insert_self ..⟩),?_,
    hh j (ht.symm ▸ Finset.mem_insert_self ..) (fun h => hj (Finset.mem_insert_of_mem h)),
    hh l hlt hl⟩
  intro i hi
  rw [weight,le_antisymm (hf i) ((GD.root_mem hn).mp (hv hi))]
  decide


end J2.Fourteen392
