module

public import J2.Orbit360.Small

/-! # Frobenius on the seven simple positions -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


theorem moments_zero {v : ι → K} (hi : i ∈ S) (hh : Set.InjOn h S)
    (hm : ∀ n < S.card, (∑ j ∈ S, h j^n*v j) = 0) : v i = 0 := by
  let f := sites (S.erase i) h
  have hd : f.natDegree < S.card := by
    rw [show f = _ from rfl,sites_degree,Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨_,hi⟩
    omega
  have he : (∑ j ∈ S, f.eval (h j)*v j) = 0 := by
    simp only [eval_eq_sum_range' hd,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    simp only [mul_assoc,← Finset.mul_sum,hm n (Finset.mem_range.mp hn),mul_zero]
  rw [Finset.sum_eq_single_of_mem i hi] at he
  · exact (mul_eq_zero.mp he).resolve_left (by unfold f; rw [sites_gap]; exact gap_ne hi hh)
  intro j hj hn
  rw [show f = _ from rfl,sites_eval h (Finset.mem_erase.mpr ⟨hn,hj⟩),zero_mul]

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
variable [CharP K 19] {v : ι → K} {α β κ : K}

theorem seventh (f : K[X]) (hf : f.Monic) (hd : f.natDegree = 7)
    (he : C (-2:K)*f+X*(C (3:K)*derivative f) = C κ) (z : K) (hz : f.eval z = 0) :
    z^7 = -f.coeff 0 := by
  have h₀ (n : ℕ) (hn : n < 6) : f.coeff (n+1) = 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff (n+1)) he
    rw [coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul,coeff_derivative,coeff_C,
      ite_eq_right (Nat.succ_ne_zero n)] at h
    have hu := natCast_nonzero (K := K) (p := 19)
      (show 0 < 3*n+1 by omega) (by omega)
    push_cast at hu
    exact (mul_eq_zero.mp (show (3*(n:K)+1)*f.coeff (n+1) = 0 by
      linear_combination h)).resolve_left hu
  have ht := hf.coeff_natDegree
  rw [hd] at ht
  rw [eval_eq_sum_range' (show f.natDegree < 8 by omega)] at hz
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,h₀ 0 (by decide),h₀ 1 (by decide),
    h₀ 2 (by decide),h₀ 3 (by decide),h₀ 4 (by decide),h₀ 5 (by decide)] at hz
  linear_combination hz

theorem propagate (ha : α ≠ 0) (hb : β ≠ 0) (hh : ∀ i ∈ S, h i^7 = α)
    (hv : ∀ i ∈ S, v i^3 = β) (hk : n*19 = 7*l+m)
    (hs : (∑ i ∈ S, h i^n*v i) = 0) : (∑ i ∈ S, h i^m*v i) = 0 := by
  have hx := congrArg (frobenius K 19) hs
  rw [map_zero,map_sum] at hx
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l ha) (pow_ne_zero 6 hb))
  rw [mul_zero,← hx,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [frobenius_def,mul_pow,← pow_mul,hk,pow_add,pow_mul,hh i hi,
    show v i^19 = β^6*v i by rw [← hv i hi,← pow_mul,← pow_succ]]
  ring

theorem no_wheel (hS : S.card = 7) (hx : Set.InjOn h S)
    (hh : ∀ i ∈ S, h i^7 = α)
    (hv : ∀ i ∈ S, v i^3 = β) (ha : α ≠ 0) (hb : β ≠ 0)
    (h₀ : (∑ i ∈ S, v i) = 0) (h₆ : (∑ i ∈ S, h i^6*v i) = 0) : False := by
  have h₂ := propagate ha hb hh hv (l := 16) (m := 2) (by decide) h₆
  have h₃ := propagate ha hb hh hv (l := 5) (m := 3) (by decide) h₂
  have h₁ := propagate ha hb hh hv (l := 8) (m := 1) (by decide) h₃
  have h₅ := propagate ha hb hh hv (l := 2) (m := 5) (by decide) h₁
  have h₄ := propagate ha hb hh hv (l := 13) (m := 4) (by decide) h₅
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have he := moments_zero (v := v) hi hx (by
    intro n hn
    rw [hS] at hn
    interval_cases n
    · simpa using h₀
    all_goals assumption)
  exact hb ((hv i hi).symm.trans (by simp [he]))


theorem wheel_obstruction (hS : S.card = 7) (hj : j ∉ S)
    (hw : ∀ i ∈ S, w i = 3) (hw' : w j = -2)
    (hx : Set.InjOn h (insert j S : Finset ι)) (hc : κ ≠ 0) (hs : Signed (insert j S) h w κ (C 1))
    (hv : ∀ i ∈ S, v i^3*(gap S h i)^4 = β) (hb : β ≠ 0)
    (h₀ : (∑ i ∈ S, v i) = 0) (h₁ : (∑ i ∈ S, h i*v i) = 0) : False := by
  let Y (i : ι) := h i - h j
  have he (i : ι) : h i = h j+1*Y i := by simp [Y]
  have hy : Set.InjOn Y (insert j S : Finset ι) := fun i hi k hk h' => hx hi hk (sub_left_inj.mp h')
  have hg (i : ι) (hi : i ∈ S) : gap S h i = gap S Y i := by
    simpa using gap_affine hi h Y (h j) 1 (fun i _ => he i)
  have ht : Signed (insert j S) Y w κ (C 1) := by
    intro i hi
    have h' := hs i hi
    rw [gap_affine hi h Y (h j) 1 (fun k _ => he k),one_pow,one_mul,eval_C] at h'
    rwa [eval_C]
  have hN := ht.numerator_eq hy (by simp)
  rw [numerator_insert Y w hj,hw',show Y j = 0 by simp [Y],map_zero,sub_zero,
    numerator_const (n := 3) Y (fun i hi => by norm_num [hw i hi])] at hN
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] at hN
  let α := -(sites S Y).coeff 0
  have hY (i : ι) (hi : i ∈ S) : Y i ^7 = α :=
    seventh _ (sites_monic _ _) ((sites_degree _ _).trans hS) hN _ (sites_eval _ hi)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have ha : α ≠ 0 := by
    rw [← hY i hi]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun hn => hj (hx (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_self ..) hn ▸ hi))
  have hn : (3:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 19) (by decide : 0 < 3) (by decide)
  refine no_wheel (v := fun i => Y i*v i) hS (hy.mono (Finset.subset_insert j S))
    hY (β := 3^4*β*α/κ^4) ?_ ha (by positivity) ?_ ?_
  · intro i hi
    have h' := ht i (Finset.mem_insert_of_mem hi)
    rw [hw i hi,gap_insert Y hj hi,show Y j = 0 by simp [Y],sub_zero,eval_C,mul_one] at h'
    norm_num only [Int.cast_ofNat] at h'
    rw [eq_div_iff (pow_ne_zero _ hc),← h',← hv i hi,← hY i hi,hg i hi]
    ring
  · simp only [Y,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,h₀,mul_zero,sub_zero]
  rw [← mul_zero α,← h₀,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc,← pow_succ,hY i hi]

end J2.Orbit360
