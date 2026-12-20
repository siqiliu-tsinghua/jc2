module

public import J2.Fourteen392.Near

/-! # Normalizing the two possible signed configurations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

def form (F G : K[X]) :=
  18*(F*G)+3*(X*derivative F*G)-2*(F*(X*derivative G))

structure Support (n m : ℕ) (F G : K[X]) : Prop where
  left : F.Monic
  right : G.Monic
  df : F.natDegree = n
  dg : G.natDegree = m
  nf : F.coeff 0 ≠ 0
  ng : G.coeff 0 ≠ 0
  scale : G.coeff (m-1) = 1 ∨ G.coeff (m-1) = 0
  base : ∃ κ, form F G = C κ

theorem numerator_same {ι : Type*} {V : Finset ι} {w : ι → ℤ}
    (Y : ι → K) (a : ℤ) (h : ∀ i ∈ V, w i = a) :
    numerator V Y w = C (a:K)*derivative (sites V Y) := by
  unfold numerator sites
  rw [derivative_prod_finset,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi,derivative_X_sub_C,mul_one]

theorem form_eq {ι : Type*} [Zero ι] {w : ι → ℤ} {V M : Finset ι}
    {Y : ι → K} {κ : K} (h₀ : Y 0 = 0)
    (hw : w 0 = 18) (hv : ∀ i ∈ V, w i = 3) (hm : ∀ i ∈ M, w i = -2)
    (hz : 0 ∉ V ∪ M) (hd : Disjoint V M)
    (he : numerator (insert 0 (V ∪ M)) Y w = C κ) :
    form (sites V Y) (sites M Y) = C κ := by
  rw [numerator_insert Y w hz,hw,h₀,numerator_union Y w hd,
    numerator_same Y 3 hv,numerator_same Y (-2) hm,
    show sites (V ∪ M) Y = sites V Y * sites M Y from Finset.prod_union hd] at he
  rw [← he,form]
  norm_num [map_ofNat]
  ring


theorem normalize (hm : 0 < M.card) (y : K → O) :
    ∃ q : ResidueField O, q ≠ 0 ∧
      ((sites M (position y q)).coeff (M.card-1) = 1 ∨
        (sites M (position y q)).coeff (M.card-1) = 0) := by
  let Y i := red y i-red y 0
  by_cases hz : (sites M Y).coeff (M.card-1) = 0
  · exact ⟨1,one_ne_zero,.inr (by rwa [show position y 1 = Y by funext i; simp [position,Y]])⟩
  let q := (sites M Y).coeff (M.card-1)
  have hq : q ≠ 0 := hz
  refine ⟨q,hq,.inl ?_⟩
  have he := sites_affine M Y (position y q) 0 q fun i _ => by
    rw [position,zero_add,mul_div_cancel₀ _ hq]
  rw [map_zero,zero_add] at he
  have hh := Good.coeff_dilate q (sites M Y) (M.card-1)
  change ((sites M Y).comp _).coeff _ = q*_ at hh
  rw [he,coeff_C_mul,← pow_succ',Nat.sub_add_cancel hm] at hh
  exact mul_left_cancel₀ (pow_ne_zero M.card hq) (hh.trans (mul_one _).symm)

theorem Group29.support (h : Group29 f u S T x y t a d c) {m n : ℕ}
    (ht : T.card = 1+n+m) (hv : (u ∩ T).card = n) (hp : 0 < m) :
    ∃ (q : ResidueField O) (G : Polynomial (ResidueField O)), q ≠ 0 ∧
      Support n m (sites (u ∩ T) (position y q)) G := by
  let V := u ∩ T
  let M := T \ insert 0 V
  have h₀ : 0 ∉ V := fun hh => h.light.nz (Finset.mem_inter.mp hh).1
  have hs : insert 0 V ⊆ T := Finset.insert_subset h.zero Finset.inter_subset_right
  have hm : M.card = m := by
    rw [show M = T \ insert 0 V by rfl,Finset.card_sdiff_of_subset hs,
      Finset.card_insert_of_notMem h₀,ht,hv]
    omega
  have hh (i) (hi : i ∈ M) : i ∉ insert 0 V := (Finset.mem_sdiff.mp hi).2
  have hz : 0 ∉ V ∪ M := fun hi => (Finset.mem_union.mp hi).elim h₀
    (fun h => hh _ h (Finset.mem_insert_self ..))
  have hd : Disjoint V M := Finset.disjoint_left.mpr fun i hi hj =>
    hh _ hj (Finset.mem_insert_of_mem hi)
  have hT : insert 0 (V ∪ M) = T := by
    rw [← Finset.insert_union,Finset.union_sdiff_of_subset hs]
  have hu (i) (hi : i ∈ V) : weight f i = 3 := by
    rw [weight,h.light.order _ (Finset.mem_inter.mp hi).1]; decide
  have hw (i) (hi : i ∈ M) : weight f i = -2 := by
    have he : i ∉ f.roots.toFinset := by
      rw [h.light.roots]
      intro hj
      apply hh i hi
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hj,(Finset.mem_sdiff.mp hi).1⟩)
    rw [GD.root_mem h.nonzero] at he
    rw [weight,Nat.eq_zero_of_not_pos he]; decide
  obtain ⟨κ,_,hκ⟩ := h.close.signed
  obtain ⟨q,hq,hr⟩ := normalize (show 0 < M.card by omega) y
  have he := numerator_affine T (red y) (position y q) (weight f) (red y 0) q
    (fun i _ => by simp [position,mul_div_cancel₀ _ hq])
  rw [hκ.numerator_eq h.close.distinct (by omega),C_comp,← hT] at he
  have ho := C_ne_zero.mpr (pow_ne_zero ((insert 0 (V ∪ M)).card-1) hq)
  have hh' := form_eq (show position y q 0 = 0 by simp [position])
    (show weight f 0 = 18 by rw [weight,h.mixed.1]; decide) hu hw hz hd
    (κ := κ/q^((insert 0 (V ∪ M)).card-1)) (by
      apply mul_left_cancel₀ ho
      rw [← he,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hq)])
  have hn {L : Finset K} (hl : L ⊆ T) (hz : 0 ∉ L) :
      (sites L (position y q)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,sites,eval_prod,Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero,position]
    exact div_ne_zero (sub_ne_zero.mpr fun he => hz ((h.close.distinct (hl hi) h.zero he : i = 0) ▸ hi)) hq
  rw [hm] at hr
  exact ⟨q,_,hq,sites_monic _ _,sites_monic _ _,(sites_degree ..).trans hv,
    (sites_degree ..).trans hm,hn Finset.inter_subset_right h₀,
    hn Finset.sdiff_subset (fun he => hz (Finset.mem_union_right _ he)),hr,_,hh'⟩


end J2.Fourteen392
