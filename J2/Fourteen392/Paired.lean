module

public import J2.Fourteen392.JoinedMod
public import J2.Fourteen392.Support

/-! # 两个四重根所在的二十九进组 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem FourSites.count_in (h : FourSites f 1 u) (hn : f ≠ 0) (T : Finset K) :
    (∑ i ∈ T, f.rootMultiplicity i) = (u ∩ T).card + (if 0 ∈ T then 4 else 0) + (if 1 ∈ T then 4 else 0) := by
  have he : u ∩ T = T.filter (· ∈ u) := by ext; simp [and_comm]
  rw [he,Finset.card_filter,show (if 0 ∈ T then 4 else 0 : ℕ) =
    ∑ i ∈ T, if i = 0 then 4 else 0 by rw [Finset.sum_ite_eq'],
    show (if 1 ∈ T then 4 else 0 : ℕ) =
    ∑ i ∈ T, if i = 1 then 4 else 0 by rw [Finset.sum_ite_eq']]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hz : i = 0
  · simp [hz,h.nz,h.atZero]
  by_cases ho : i = 1
  · simp [ho,h.na,h.atOther]
  by_cases hu : i ∈ u
  · simp [hu,hz,ho,h.order _ hu]
  have hf : i ∉ f.roots.toFinset := by simp [h.roots,hz,ho,hu]
  rw [GD.root_mem hn] at hf
  simp [hz,ho,hu,Nat.eq_zero_of_not_pos hf]

theorem FourSites.inner (h : FourSites f 1 u) (hn : f ≠ 0)
    (hw : 29 ∣ ∑ i ∈ T, weight f i) (hp : 0 < ∑ i ∈ T, weight f i) :
    0 ∈ T ∧ 1 ∈ T ∧ (T.card = 8 ∧ (u ∩ T).card = 1 ∨ T.card = 13 ∧ (u ∩ T).card = 3) := by
  rw [weight_sum,h.count_in hn] at hw hp
  have := h.count
  have h₁ := Finset.card_le_card (show u ∩ T ⊆ u from Finset.inter_subset_left)
  have h₂ := Finset.card_le_card (show u ∩ T ⊆ T from Finset.inter_subset_right)
  have hi (hz : (0:K) ∈ T) : (u ∩ T).card+1 ≤ T.card := by
    have he := Finset.card_le_card (Finset.insert_subset hz
      (show u ∩ T ⊆ T from Finset.inter_subset_right))
    rwa [Finset.card_insert_of_notMem (fun h' => h.nz (Finset.mem_inter.mp h').1)] at he
  have hj (hz : (1:K) ∈ T) : (u ∩ T).card+1 ≤ T.card := by
    have he := Finset.card_le_card (Finset.insert_subset hz
      (show u ∩ T ⊆ T from Finset.inter_subset_right))
    rwa [Finset.card_insert_of_notMem (fun h' => h.na (Finset.mem_inter.mp h').1)] at he
  have h₄ : (u ∩ T).card ≤ 4 := by omega
  obtain ⟨m,hm⟩ := hw
  rw [hm] at hp
  by_cases h₀ : (0:K) ∈ T
  · specialize hi h₀
    by_cases ho : (1:K) ∈ T
    · rw [ite_eq_left h₀,ite_eq_left ho] at hm
      exact ⟨h₀,ho,by interval_cases (u ∩ T).card <;> omega⟩
    rw [ite_eq_left h₀,ite_eq_right ho] at hm
    interval_cases (u ∩ T).card <;> omega
  by_cases ho : (1:K) ∈ T
  · specialize hj ho
    rw [ite_eq_right h₀,ite_eq_left ho] at hm
    interval_cases (u ∩ T).card <;> omega
  rw [ite_eq_right h₀,ite_eq_right ho] at hm
  omega

structure Paired29 (f : K[X]) (u S T : Finset K) (x y : K → O) (t : K) (a d c : O) : Prop where
  one : 1 ∈ T
  nonzero : f ≠ 0
  light : FourSites f 1 u
  sub : insert 0 (insert 1 u) ⊆ S
  width : t ≠ 0
  affine : ∀ i ∈ S, ∀ j ∈ S, i-j = t*O.subtype (x i-x j)
  base : Configuration S x (weight f) c 29
  fibre : T = ClockReduction.fibre S (red x) (red x 0)
  close : Resolved T x y (weight f) c a d
  shape : T.card = 8 ∧ (u ∩ T).card = 1 ∨ T.card = 13 ∧ (u ∩ T).card = 3

theorem Paired29.zero (h : Paired29 f u S T x y t a d c) : 0 ∈ T := by
  rw [h.fibre]
  exact mem_fibre.mpr ⟨h.sub (Finset.mem_insert_self ..),rfl⟩

theorem Paired29.root (h : Paired29 f u S T x y t a d c) (hi : i ∈ u) : i ∈ S :=
  h.sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))

theorem Paired29.other (h : Paired29 f u S T x y t a d c) (hi : i ∈ S) (hi' : i ∉ T) :
    red x i ≠ red x 0 := fun he => hi' (by rw [h.fibre]; exact mem_fibre.mpr ⟨hi,he⟩)

theorem Paired29.bound (h : Paired29 f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∉ T)
    (hw : 29 ∣ ∑ j ∈ M, weight f j) (hM : M = ClockReduction.fibre S (red x) (red x i)) :
    1 < M.card ∧ (T.card-1)*((u ∩ M).card-1) < (M.card-1)*((u ∩ T).card+4) := by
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
  have hn' : 1 ∉ M := by
    rw [hM]
    have ho := h.one
    rw [h.fibre] at ho
    exact fun he => h.other (h.root hi) hi'
      ((mem_fibre.mp he).2.symm.trans (mem_fibre.mp ho).2)
  have hp : 0 < (u ∩ M).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hu⟩⟩
  have hs : u ∩ M ∪ u ∩ T ⊆ u :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,h.light.count] at hh
  have := Finset.card_le_card (show u ∩ M ⊆ M from Finset.inter_subset_right)
  rw [weight_sum,h.light.count_in h.nonzero,ite_eq_right hn,ite_eq_right hn',Nat.add_zero] at hw
  rcases h.shape with ⟨ht,hv⟩|⟨ht,hv⟩ <;> rw [ht,hv] <;>
    have h₃ : (u ∩ M).card ≤ 3 := by omega
  all_goals interval_cases (u ∩ M).card <;> omega

variable {P Q : Plane K} {J γ δ : K}

theorem Twin.group [CharZero K] [IsAlgClosed K] (h : Twin P Q f J u)
    (O : ValuationSubring K)
    [CharP (ResidueField O) 29] : ∃ S T x y t a d c, Paired29 (O := O) f u S T x y t a d c := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hl (z) : f.rootMultiplicity z ≤ 4 := by
    rcases h.orders z with he|he <;> omega
  obtain ⟨S,x,r,t,c,hu,ht,hx,hg,hw⟩ := h.setup hl O
  rw [h.roots] at hu
  obtain ⟨z,hz,hp⟩ := hg.positive hw
  obtain ⟨h₀,h₁,hh⟩ := h.inner h.monic.ne_zero (hg.dvd hz) hp
  obtain ⟨y,a,d,_,hR⟩ := hg.resolve (z := z) (by omega)
  refine ⟨S,_,x,y,t,a,d,c,h₁,h.monic.ne_zero,h.toFourSites,hu,ht,?_,hg,?_,hR,hh⟩
  · intro i hi j hj
    rw [map_sub,mul_sub]
    linear_combination hx i hi - hx j hj
  rw [(mem_fibre.mp h₀).2]

theorem Paired29.pair (h : Paired29 f u S T x y t a d c) (hi : i ∈ S) :
    i = t*O.subtype (x i-x 0) := by
  simpa using h.affine i hi 0 (h.sub (Finset.mem_insert_self ..))

theorem Paired29.diff (h : Paired29 f u S T x y t a d c) (hi : i ∈ T) (hj : j ∈ T) :
    i-j = t*O.subtype d*O.subtype (y i-y j) := by
  have hs : T ⊆ S := by rw [h.fibre]; exact fibre_sub _ _ _
  rw [h.affine _ (hs hi) _ (hs hj),h.close.scale i hi,h.close.scale j hj,
    add_sub_add_left_eq_sub,← mul_sub,map_mul,mul_assoc]

theorem Paired29.single (h : Paired29 f u S T x y t a d c) (hi : i ∈ T) :
    i = t*O.subtype d*O.subtype (y i-y 0) := by simpa using h.diff hi h.zero


end J2.Fourteen392
