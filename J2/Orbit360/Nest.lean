module

public import J2.Orbit360.Satellites

/-! # Sizes of the fibres in the mixed octic -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem Satellites.count_in (h : Satellites f u) (hm : Mixed f) (hn : f ≠ 0) (T : Finset K) :
    (∑ i ∈ T, f.rootMultiplicity i) = (u ∩ T).card + (if 0 ∈ T then 4 else 0) := by
  have he : u ∩ T = T.filter (· ∈ u) := by ext; simp [and_comm]
  rw [he,Finset.card_filter,show (if 0 ∈ T then 4 else 0 : ℕ) =
    ∑ i ∈ T, if i = 0 then 4 else 0 by rw [Finset.sum_ite_eq']]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hz : i = 0
  · simp [hz,h.nz,hm.1]
  by_cases hu : i ∈ u
  · simp [hu,hz,h.order _ hu]
  have hf : i ∉ f.roots.toFinset := by simp [h.roots,hz,hu]
  rw [GD.root_mem hn] at hf
  simp [hz,hu,Nat.eq_zero_of_not_pos hf]

theorem Satellites.inner (h : Satellites f u) (hm : Mixed f) (hn : f ≠ 0)
    (hw : 19 ∣ ∑ i ∈ T, weight f i) (hp : 0 < ∑ i ∈ T, weight f i) :
    0 ∈ T ∧ (T.card = 3 ∧ (u ∩ T).card = 1 ∨ T.card = 8 ∧ (u ∩ T).card = 3) := by
  rw [weight_sum,h.count_in hm hn] at hw hp
  have := h.count
  have := Finset.card_le_card (show u ∩ T ⊆ u from Finset.inter_subset_left)
  have := Finset.card_le_card (show u ∩ T ⊆ T from Finset.inter_subset_right)
  have h₄ : (u ∩ T).card ≤ 4 := by omega
  by_cases ht : 0 ∈ T
  · refine ⟨ht,?_⟩
    rw [ite_eq_left ht] at hw hp
    interval_cases (u ∩ T).card <;> omega
  exfalso
  rw [ite_eq_right ht] at hp hw
  interval_cases (u ∩ T).card <;> omega

structure Nest (f : K[X]) (u S T : Finset K) (x y : K → O) (t : K) (a d c : O) : Prop where
  mixed : Mixed f
  nonzero : f ≠ 0
  light : Satellites f u
  sub : insert 0 u ⊆ S
  width : t ≠ 0
  affine : ∀ i ∈ S, ∀ j ∈ S, i-j = t*O.subtype (x i-x j)
  base : Configuration S x (weight f) c 19
  fibre : T = ClockReduction.fibre S (red x) (red x 0)
  close : Resolved T x y (weight f) c a d
  shape : T.card = 3 ∧ (u ∩ T).card = 1 ∨ T.card = 8 ∧ (u ∩ T).card = 3

theorem Nest.zero (h : Nest f u S T x y t a d c) : 0 ∈ T := by
  rw [h.fibre]
  exact mem_fibre.mpr ⟨h.sub (Finset.mem_insert_self ..),rfl⟩

theorem Nest.root (h : Nest f u S T x y t a d c) (hi : i ∈ u) : i ∈ S :=
  h.sub (Finset.mem_insert_of_mem hi)

theorem Nest.choose (h : Nest f u S T x y t a d c) : ∃ i, i ∈ u ∧ i ∈ T := by
  have := h.shape
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (u ∩ T).card by omega)
  exact ⟨i,Finset.mem_inter.mp hi⟩

theorem Nest.other (h : Nest f u S T x y t a d c) (hi : i ∈ S) (hi' : i ∉ T) :
    red x i ≠ red x 0 := fun he => hi' (by rw [h.fibre]; exact mem_fibre.mpr ⟨hi,he⟩)

theorem Nest.bound (h : Nest f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∉ T)
    (hw : 19 ∣ ∑ j ∈ M, weight f j) (hM : M = ClockReduction.fibre S (red x) (red x i)) :
    1 < M.card ∧ (T.card-1)*((u ∩ M).card-1) < M.card-1 := by
  have hu : i ∈ M := by rw [hM]; exact mem_fibre.mpr ⟨h.root hi,rfl⟩
  have hd : Disjoint (u ∩ M) (u ∩ T) := by
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    apply h.other (h.root hi) hi'
    rw [hM] at hj
    rw [h.fibre] at hk
    exact (mem_fibre.mp (Finset.mem_inter.mp hj).2).2.symm.trans
      (mem_fibre.mp (Finset.mem_inter.mp hk).2).2
  have hn : 0 ∉ M := by
    rw [hM]
    exact fun he => h.other (h.root hi) hi' (mem_fibre.mp he).2.symm
  have hp : 0 < (u ∩ M).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hu⟩⟩
  have hs : u ∩ M ∪ u ∩ T ⊆ u :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,h.light.count] at hh
  have := Finset.card_le_card (show u ∩ M ⊆ M from Finset.inter_subset_right)
  rw [weight_sum,h.light.count_in h.mixed h.nonzero,ite_eq_right hn,Nat.add_zero] at hw
  rcases h.shape with ⟨ht,hv⟩|⟨ht,hv⟩ <;> rw [ht] <;>
    have h₃ : (u ∩ M).card ≤ 3 := by omega
  all_goals interval_cases (u ∩ M).card <;> omega

variable {P Q : Plane K} {J γ δ : K}

theorem Octic.nest [CharZero K] [IsAlgClosed K] (h : Octic P Q f J γ δ)
    (hm : Mixed f) (hs : Satellites f u) (O : ValuationSubring K)
    [CharP (ResidueField O) 19] : ∃ S T x y t a d c, Nest (O := O) f u S T x y t a d c := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hl (z) : f.rootMultiplicity z ≤ 4 := by
    by_cases he : z = 0
    · rw [he,hm.1]
    exact (hm.2 _ he).trans (by decide)
  obtain ⟨S,x,r,t,c,hu,ht,hx,hg,hw⟩ := h.setup hl O
  rw [hs.roots] at hu
  obtain ⟨z,hz,hp⟩ := hg.positive hw
  obtain ⟨h₀,hh⟩ := hs.inner hm h.monic.ne_zero (hg.dvd hz) hp
  obtain ⟨y,a,d,_,hR⟩ := hg.resolve (z := z) (by omega)
  refine ⟨S,_,x,y,t,a,d,c,hm,h.monic.ne_zero,hs,hu,ht,?_,hg,?_,hR,hh⟩
  · intro i hi j hj
    rw [map_sub,mul_sub]
    linear_combination hx i hi - hx j hj
  rw [(mem_fibre.mp h₀).2]

end J2.Orbit360
