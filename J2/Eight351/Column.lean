module

public import J2.Eight351.Phase
public import J2.TwoFiftyFive.Triple.Column
public import J2.Octuple.Signal

/-! # The common weighted difference at three cancelling octuple sites -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}
open TripleClock (label)
open TwoFiftyFive.Triple (weightProduct product_map product_outer product_affine)
variable {K : Type*} [Field K] {i : ι}
open Octuple Poles Eightfold
open TwoFiftyFive.Triple (eval_amplitude)

theorem square_phase (s : Finset ι) (x : ι → K) (m : ι → ℕ) (i : ι) :
    weightProduct s x m i ^ 2 = ClockReduction.gap (fibre s m 8) x i ^ 13 * phase s x m i := by
  have he : (fibre s m 8).erase i = (s.erase i).filter (fun j => m j = 8) := by
    ext j
    simp only [Finset.mem_erase,mem_fibre,Finset.mem_filter]
    tauto
  unfold phase weightProduct ClockReduction.gap
  rw [he,Finset.prod_filter,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply,exponent]
  by_cases hj : m j = 8
  · rw [ite_eq_left hj,ite_eq_left hj,hj]
    ring
  rw [ite_eq_right hj,ite_eq_right hj,one_pow,one_mul,← pow_mul,Nat.mul_comm]

variable {f : K[X]} {z w u J a b c q : K}

theorem trio_fibre (h : Trio f z w u) : group f 8 = {z,w,u} := by
  ext i
  rw [mem_group (by decide : 0 < 8)]
  by_cases hi : i ∈ [z,w,u]
  · simpa [h.high i hi] using hi
  have hh := h.low i hi
  simp [show f.rootMultiplicity i ≠ 8 by omega]
  simpa using hi

theorem common (h : Trio f z w u) (ha : a ≠ 0)
    (h₀ : a+b+c = 0) (h₁ : z*a+w*b+u*c = 0)
    (ha' : Angle.Law (3*J) (amplitude f 8 z) a)
    (hb' : Angle.Law (3*J) (amplitude f 8 w) b)
    (hc' : Angle.Law (3*J) (amplitude f 8 u) c) :
    ∃ q ≠ 0, ∀ i ∈ group f 8, ∃ v, Angle.Law (3*J) (amplitude f 8 i) v ∧
      ClockReduction.gap (group f 8) id i * v = q := by
  have hn := h.distinct
  simp at hn
  obtain ⟨_,⟨hzw,hzu⟩,hwu⟩ := hn
  rw [trio_fibre h]
  refine ⟨(z-w)*(z-u)*a,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hzw)
    (sub_ne_zero.mpr hzu)) ha,?_⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi <;> subst i
  · exact ⟨a,ha',by simp [ClockReduction.gap,hzw,hzu,hwu]⟩
  · refine ⟨b,hb',?_⟩
    rw [ClockReduction.gap,Finset.erase_insert_of_ne hzw]
    simp [hzu,hwu]
    linear_combination -(z-w)*(h₁-u*h₀)
  refine ⟨c,hc',?_⟩
  rw [ClockReduction.gap,Finset.erase_insert_of_ne hzu,Finset.erase_insert_of_ne hwu]
  simp [hzw]
  linear_combination -(z-u)*(h₁-w*h₀)

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem balanced_of_common {s : Finset K} {m : K → ℕ}
    (hf : f = ∏ i ∈ s, (X-C i)^m i) (hg : fibre s m 8 = group f 8)
    (hq : q ≠ 0) (h : ∀ i ∈ group f 8, ∃ v, Angle.Law (3*J) (amplitude f 8 i) v ∧
      ClockReduction.gap (group f 8) id i * v = q) : Balanced s id m := by
  refine ⟨256*(3*J)^3/(13^3*q^13),fun i hi hm => ?_⟩
  obtain ⟨v,⟨k,hk,he⟩,hv⟩ := h i (hg ▸ (mem_fibre.mpr ⟨hi,hm⟩ : i ∈ fibre s m 8))
  have ht := eval_amplitude hf hi
  rw [hm] at ht
  rw [ht,square_phase,hg] at he
  refine ⟨k,hk,?_⟩
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hq)),← hv]
  linear_combination -he

end Reduction

end J2.Eight351
