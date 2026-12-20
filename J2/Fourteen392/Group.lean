module

public import J2.Fourteen392.Sum
public import J2.Orbit360.Distance

/-! # The group containing a single fourfold point at 29 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem EightSites.count_in (h : EightSites f u) (hm : Mixed f) (hn : f ≠ 0) (T : Finset K) :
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

theorem EightSites.inner (h : EightSites f u) (hm : Mixed f) (hn : f ≠ 0)
    (hw : 29 ∣ ∑ i ∈ T, weight f i) (hp : 0 < ∑ i ∈ T, weight f i) :
    0 ∈ T ∧ (T.card = 8 ∧ (u ∩ T).card = 5 ∨ T.card = 13 ∧ (u ∩ T).card = 7) := by
  rw [weight_sum,h.count_in hm hn] at hw hp
  have := h.count
  have := Finset.card_le_card (show u ∩ T ⊆ u from Finset.inter_subset_left)
  have := Finset.card_le_card (show u ∩ T ⊆ T from Finset.inter_subset_right)
  have h₄ : (u ∩ T).card ≤ 8 := by omega
  by_cases ht : 0 ∈ T
  · refine ⟨ht,?_⟩
    rw [ite_eq_left ht] at hw hp
    have hh := Finset.card_le_card (Finset.insert_subset ht
      (show u ∩ T ⊆ T from Finset.inter_subset_right))
    rw [Finset.card_insert_of_notMem (fun h' => h.nz (Finset.mem_inter.mp h').1)] at hh
    obtain ⟨m,hv⟩ := hw
    have hm' : m = 1 := by omega
    omega
  exfalso
  rw [ite_eq_right ht] at hp hw
  obtain ⟨m,hv⟩ := hw
  omega

structure Group29 (f : K[X]) (u S T : Finset K) (x y : K → O) (t : K) (a d c : O) : Prop where
  mixed : Mixed f
  nonzero : f ≠ 0
  light : EightSites f u
  sub : insert 0 u ⊆ S
  width : t ≠ 0
  affine : ∀ i ∈ S, ∀ j ∈ S, i-j = t*O.subtype (x i-x j)
  base : Configuration S x (weight f) c 29
  fibre : T = ClockReduction.fibre S (red x) (red x 0)
  close : Resolved T x y (weight f) c a d
  shape : T.card = 8 ∧ (u ∩ T).card = 5 ∨ T.card = 13 ∧ (u ∩ T).card = 7

theorem Group29.zero (h : Group29 f u S T x y t a d c) : 0 ∈ T := by
  rw [h.fibre]
  exact mem_fibre.mpr ⟨h.sub (Finset.mem_insert_self ..),rfl⟩

theorem Group29.root (h : Group29 f u S T x y t a d c) (hi : i ∈ u) : i ∈ S :=
  h.sub (Finset.mem_insert_of_mem hi)

theorem Group29.other (h : Group29 f u S T x y t a d c) (hi : i ∈ S) (hi' : i ∉ T) :
    red x i ≠ red x 0 := fun he => hi' (by rw [h.fibre]; exact mem_fibre.mpr ⟨hi,he⟩)

theorem Group29.bound (h : Group29 f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∉ T)
    (hw : 29 ∣ ∑ j ∈ M, weight f j) (hM : M = ClockReduction.fibre S (red x) (red x i)) :
    1 < M.card ∧ (T.card-1)*((u ∩ M).card-1) < (M.card-1)*(u ∩ T).card := by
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
  rcases h.shape with ⟨ht,hv⟩|⟨ht,hv⟩ <;> rw [ht,hv] <;>
    have h₃ : (u ∩ M).card ≤ 3 := by omega
  all_goals interval_cases (u ∩ M).card <;> omega

variable {P Q : Plane K} {J γ δ : K}

theorem Twelve.group [CharZero K] [IsAlgClosed K] (h : Twelve P Q f J)
    (hm : Mixed f) (hs : EightSites f u) (O : ValuationSubring K)
    [CharP (ResidueField O) 29] : ∃ S T x y t a d c, Group29 (O := O) f u S T x y t a d c := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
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

theorem Group29.pair (h : Group29 f u S T x y t a d c) (hi : i ∈ S) :
    i = t*O.subtype (x i-x 0) := by
  simpa using h.affine i hi 0 (h.sub (Finset.mem_insert_self ..))

theorem Group29.diff (h : Group29 f u S T x y t a d c) (hi : i ∈ T) (hj : j ∈ T) :
    i-j = t*O.subtype d*O.subtype (y i-y j) := by
  have hs : T ⊆ S := by rw [h.fibre]; exact fibre_sub _ _ _
  rw [h.affine _ (hs hi) _ (hs hj),h.close.scale i hi,h.close.scale j hj,
    add_sub_add_left_eq_sub,← mul_sub,map_mul,mul_assoc]

theorem Group29.single (h : Group29 f u S T x y t a d c) (hi : i ∈ T) :
    i = t*O.subtype d*O.subtype (y i-y 0) := by simpa using h.diff hi h.zero

theorem Group29.gap (h : Group29 f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T) :
    residue O (y i-y 0) ≠ 0 := by
  rw [map_sub,sub_ne_zero]
  exact fun he => h.light.nz ((h.close.distinct hi' h.zero he : i = 0) ▸ hi)

theorem Group29.cross (h : Group29 f u S T x y t a d c) (hj : j ∈ u) (hi : i ∈ u) :
    j/(j-i) = O.subtype (x j-x 0)/O.subtype (x j-x i) := by
  conv_lhs =>
    lhs; rw [h.pair (h.root hj)]
  rw [h.affine _ (h.root hj) _ (h.root hi),mul_div_mul_left _ _ h.width]


end J2.Fourteen392
