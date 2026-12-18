module

public import J2.Small360.Quartic

/-! # Detecting the two actual child types by the clock -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f g S : K[X]} {b c z t : K}
open Poles

def quad (b c : K) := X^2 + C b*X + C c

theorem quad_second (hc : c ≠ 0) (hb : 3*b^2 = 5*c) (t : K) :
    (quad b c).rootMultiplicity t ≠ 2 := by
  by_cases hz : (quad b c).IsRoot t
  · have he : t^2+b*t+c = 0 := by simpa [quad,IsRoot] using hz
    have hd : (derivative (quad b c)).eval t ≠ 0 := by
      intro hh
      have hh' : 2*t+b = 0 := by norm_num [quad] at hh; exact hh
      exact hc (by linear_combination 12*he/7 - 3*(2*t+b)*hh'/7 + hb/7)
    rw [simple_order hz hd]
    decide
  rw [rootMultiplicity_eq_zero hz]
  decide

theorem quad_first (hb : b^2 = 4*c) (t : K) : (quad b c).rootMultiplicity t ≠ 1 := by
  have he : quad b c = (X+C (b/2))^2 := by
    have ht : b/2*(b/2) = c := by linear_combination hb/4
    have hx := congrArg C ht
    rw [map_mul] at hx
    unfold quad
    have h' : C (b/2)+C (b/2) = C b := by rw [← map_add,add_halves]
    rw [← hx,← h']
    ring
  rw [he,order_pow (X_add_C_ne_zero _)]
  omega

variable [IsAlgClosed K]

theorem quartic_type (hf : f.Monic) (hd : f.natDegree = 5)
    (ht : ∀ t, f.rootMultiplicity t ≤ 3) (hz : f.rootMultiplicity z = 3)
    (h : Clock 4 5 f S 1) :
    (1764*(amplitude f 3 z)^3*S.leadingCoeff^2 = 540 ∧ ∀ t, f.rootMultiplicity t ≠ 2) ∨
    (1764*(amplitude f 3 z)^3*S.leadingCoeff^2 = 2500 ∧ ∀ t, f.rootMultiplicity t ≠ 1) := by
  have hs : S.natDegree = 4 := by
    have hd' : 0 < f.natDegree := by omega
    have hh : 1 < S.natDegree := by
      by_contra! hh
      obtain ⟨t,he⟩ := h.linear_root hd' hh
      have := ht t
      omega
    have := h.degree hd' hh
    omega
  obtain ⟨g,hg,h₀⟩ := order_factor hf.ne_zero z
  rw [hz] at hg
  have hm : g.Monic := ((monic_X_sub_C _).pow 3).of_mul_monic_left (hg ▸ hf)
  have hd' : g.natDegree = 2 := by
    rw [hg,((monic_X_sub_C _).pow _).natDegree_mul hm,natDegree_pow,natDegree_X_sub_C] at hd
    omega
  let q := g.comp (X+C z)
  have hq : q.natDegree = 2 := by unfold q; rw [natDegree_comp,natDegree_X_add_C,mul_one,hd']
  have hm' : q.Monic := hm.comp (monic_X_add_C _) (by simp)
  have h₁ : q.coeff 2 = 1 := hq ▸ hm'.coeff_natDegree
  have h₂ : q.coeff 0 = g.eval z := by simp [q,coeff_zero_eq_eval_zero]
  let b := q.coeff 1
  have he : q = quad b (g.eval z) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow,hq]
    simp only [Finset.sum_range_succ,h₂,h₁,Finset.range_zero,Finset.sum_empty,map_one,pow_zero,
      pow_one,one_mul,mul_one,zero_add,quad,b]
    ring
  unfold q at he
  have hc := h.translate_one z
  rw [hg,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,he] at hc
  have ho : ∀ t : K, t ≠ z → f.rootMultiplicity t = (quad b (g.eval z)).rootMultiplicity (t-z) := by
    intro t ht
    rw [← he]
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero z)) hm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr ht]),zero_add,
      order_comp hm.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel]
  have htype := clock_rows h₀ (show (S.comp (X+C z)).natDegree = 4 by
    rw [natDegree_comp,natDegree_X_add_C,mul_one,hs]) hc
  rw [leadingCoeff_comp (by simp),(monic_X_add_C _).leadingCoeff,one_pow,mul_one] at htype
  rw [amplitude_factor hg]
  rcases htype with ⟨hb,h₃⟩|⟨hb,h₃⟩
  · left
    refine ⟨h₃,fun t => ?_⟩
    by_cases hn : t = z
    · rw [hn,hz]; decide
    rw [ho t hn]
    exact quad_second h₀ hb _
  right
  refine ⟨h₃,fun t => ?_⟩
  by_cases hn : t = z
  · rw [hn,hz]; decide
  rw [ho t hn]
  exact quad_first hb _

end J2.Small360
