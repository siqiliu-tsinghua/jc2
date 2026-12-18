module

public import J2.Orbit360.Axis
public import J2.Orbit360.NestShape

/-! # Reading the normalized cubic as three distinct sites -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

open ClockReduction Board Fibre
open scoped Classical
variable {K ι : Type*} [Field K] {V : Finset ι} {i j k : ι}
    {Y v : ι → K} {z y : K} {n : ℕ}

theorem cubic_eval (y : K) : (cubic K).eval y = cycle y := by
  norm_num [cubic,cycle,map_ofNat]

theorem found (h : sites V Y = cubic K) (hy : cycle y = 0) : ∃ i ∈ V, Y i = y := by
  rw [← cubic_eval,← h,sites,eval_prod,Finset.prod_eq_zero_iff] at hy
  obtain ⟨i,hi,he⟩ := hy
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at he
  exact ⟨i,hi,he.symm⟩

theorem at_zero (h : ∀ i ∈ V, Y i ≠ 0) :
    factors V (fun i => (Y i)⁻¹) * C ((sites V Y).eval 0) = sites V Y := by
  rw [factors,sites,eval_prod,map_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [eval_sub,eval_C,eval_X,zero_sub,map_neg,sub_mul,mul_right_comm _ X,
    mul_neg,mul_neg,← map_mul,inv_mul_cancel₀ (h i hi),map_one]
  ring

variable [CharP K 19]

theorem cycle_nonzero (hy : cycle y = 0) : y ≠ 0 := by
  intro he
  rw [he] at hy
  norm_num [cycle] at hy
  exact nz19 15 (by decide) hy

theorem coordinates (h : sites V Y = cubic K) (hv : V.card = 3) :
    ∃ i j k, V = {i,j,k} ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ cycle (Y i) = 0 ∧
      Y j = Axis.other (Y i) ∧ Y k = Axis.last (Y i) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hy : cycle (Y i) = 0 := by rw [← cubic_eval,← h,sites_eval Y hi]
  obtain ⟨ha,hb,h₁,h₂,h₃⟩ := Axis.conjugates hy
  obtain ⟨j,hj,hj'⟩ := found h ha
  obtain ⟨k,hk,hk'⟩ := found h hb
  rw [← hj'] at h₁ h₃
  rw [← hk'] at h₂ h₃
  have hij : i ≠ j := fun e => h₁ (congrArg Y e)
  have hik : i ≠ k := fun e => h₂ (congrArg Y e)
  have hjk : j ≠ k := fun e => h₃ (congrArg Y e)
  refine ⟨i,j,k,?_,hij,hik,hjk,hy,hj',hk'⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
  simp [hij,hik,hjk,hv]

theorem normalized_cubic (h : sites V Y = cubic K) :
    factors V (fun i => (Y i)⁻¹) = C 16*X+C 9*X^2+C 14*X^3+1 := by
  have hh := at_zero (Y := Y) (V := V) fun i hi => cycle_nonzero
    (show cycle (Y i) = 0 by rw [← cubic_eval,← h,sites_eval Y hi])
  rw [h,cubic_eval] at hh
  norm_num [cycle,map_ofNat] at hh
  have h19 : (19:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 19
  apply mul_right_cancel₀ (C_ne_zero.mpr (nz19 15 (K := K) (by decide)))
  simp only [map_ofNat]
  unfold cubic at hh
  linear_combination hh-(12*X+7*X^2+11*X^3)*h19

end J2.Orbit360
