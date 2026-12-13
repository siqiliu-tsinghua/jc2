module

public import J2.OneFortyFour.Frame

/-! # The same seven boundary equations as in the chart of degree 126 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneFortyFour
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {e i j : ℕ}

def pair (P Q : Plane K) (i j a b : ℕ) : K :=
  ((2-(a:K))*↑(j-b:ℕ)-(b:K)*(3-↑(i-a:ℕ)))*entry P a b*entry Q (i-a) (j-b)

theorem pairs (P Q : Plane K) (i j : ℕ) :
    ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1), pair P Q i j a b =
      entry (y K*localJac 2 3 P Q) i j := by
  have he : y K*localJac 2 3 P Q = radial 2 P*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*radial 3 Q := by unfold localJac y; ring
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [pair,entry_euler,entry_radial,idx_right,← Finset.sum_sub_distrib,Int.cast_ofNat]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

namespace Frame
variable (h : Frame P Q)
include h

theorem column (n : ℕ) (hn : 2 < n) :
    ∑ b ∈ Finset.range (n+1), ((2:K)*↑(n-b:ℕ)-(b:K)*3)*entry P 0 b*entry Q 0 (n-b) = 0 := by
  simpa [pair] using (pairs P Q 0 n).trans (h.source 0 n (by omega) (by omega))

theorem start : entry P 0 1 ≠ 0 ∧ entry Q 0 1 ≠ 0 := by
  obtain ⟨J,W,hn,hw,he⟩ := h.equation
  have hf : entry (y K*W) 0 2 = 0 := by
    by_contra hh
    have ht := ((bound_y K _).mul hw) _ (mem_support_iff.mpr hh)
    rw [wt_axis,idx_right] at ht
    exact absurd ht (by decide)
  have hh := pairs P Q 0 2
  rw [he,mul_add,entry_add,hf,add_zero,
    show y K*(C J*y K) = C J*(x K^0*y K^2) by ring,entry_monomial] at hh
  norm_num [pair,Finset.sum_range_succ,h.fst.zero,h.snd.zero] at hh
  have ht : entry P 0 1*entry Q 0 1 ≠ 0 := by
    intro hz
    apply hn
    linear_combination -hh - hz
  exact ⟨left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩

set_option maxHeartbeats 1000000 in
theorem seven (hp : entry P 0 1 = 1) (hq : entry Q 0 1 = 1) :
    OneTwentySix.Seven (entry P 0 2) (entry P 0 3) (entry P 0 4)
      (entry Q 0 2) (entry Q 0 3) (entry Q 0 4) (entry Q 0 5) (entry Q 0 6) := by
  have hp' (i : ℕ) (hi : 4 < i) : entry P 0 i = 0 := h.fst.vanish (by omega)
  have hq' (i : ℕ) (hi : 6 < i) : entry Q 0 i = 0 := h.snd.vanish (by omega)
  have e₁ := h.column 3 (by decide)
  have e₂ := h.column 4 (by decide)
  have e₃ := h.column 5 (by decide)
  have e₄ := h.column 6 (by decide)
  have e₅ := h.column 7 (by decide)
  have e₆ := h.column 8 (by decide)
  have e₇ := h.column 9 (by decide)
  norm_num [Finset.sum_range_succ,h.fst.zero,h.snd.zero,hp,hq] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  simp (disch := decide) only [hp',hq',zero_mul,mul_zero,add_zero,zero_add] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  refine ⟨h.fst.low,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination 6*e₁
  · linear_combination 6*e₂
  · linear_combination 6*e₃
  · linear_combination 6*e₄
  · linear_combination 6*e₅
  · linear_combination 6*e₆
  · linear_combination 6*e₇

variable [CharZero K]

theorem standard :
    ∃ U V : Plane K, Frame U V ∧ entry U 0 1 = 1 ∧ entry V 0 1 = 1 ∧ entry U 0 2 = 5/4 := by
  obtain ⟨ha,hb⟩ := h.start
  let A := dilate 1 1 (entry P 0 1)⁻¹ P
  let B := dilate 1 1 (entry Q 0 1)⁻¹ Q
  have g : Frame A B := h.scale one_ne_zero one_ne_zero (inv_ne_zero ha) (inv_ne_zero hb)
  have h₁ : entry A 0 1 = 1 := by simp [A,entry_dilate,ha]
  have h₂ : entry B 0 1 = 1 := by simp [B,entry_dilate,hb]
  have hn := (g.seven h₁ h₂).solve.1
  let u := 5/4/entry A 0 2
  have hu : u ≠ 0 := div_ne_zero (by norm_num) hn
  refine ⟨_,_,g.scale one_ne_zero hu (inv_ne_zero hu) (inv_ne_zero hu),?_,?_,?_⟩
  · simp [entry_dilate,h₁,hu]
  · simp [entry_dilate,h₂,hu]
  · rw [entry_dilate,pow_zero,one_mul,pow_two,inv_mul_cancel_left₀ hu,div_mul_cancel₀ _ hn]

end Frame

structure Initial (P Q : Plane K) : Prop extends Frame P Q where
  p₁ : 18*entry P 0 1 = 1
  p₂ : 12*entry P 0 2 = 5
  p₃ : entry P 0 3 = 1
  p₄ : entry P 0 4 = 1
  q₁ : 576*entry Q 0 1 = 1
  q₂ : 96*entry Q 0 2 = 5
  q₃ : 3*entry Q 0 3 = 1
  q₄ : entry Q 0 4 = 1
  q₅ : 2*entry Q 0 5 = 3
  q₆ : entry Q 0 6 = 1

theorem Frame.initial [CharZero K] (h : Frame P Q) : ∃ U V : Plane K, Initial U V := by
  obtain ⟨U,V,g,hu,hv,ha⟩ := h.standard
  obtain ⟨hb,hc,hd,he,hf,hg,hh⟩ := (g.seven hu hv).solve.2 ha
  refine ⟨_,_,g.scale one_ne_zero (by norm_num : (6:K) ≠ 0)
    (by norm_num : (1/108:K) ≠ 0) (by norm_num : (1/3456:K) ≠ 0),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [entry_dilate,hu,hv,ha,hb,hc,hd,he,hf,hg,hh]

end J2.OneFortyFour
