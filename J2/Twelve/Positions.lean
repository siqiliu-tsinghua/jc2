module

public import J2.GD.OrbitCubic.Positions

/-! # The GD jet fixes the cubic of three pairs of double centers -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial GD Opposite

variable {K : Type*} [Field K] [CharZero K] {f L S T : K[X]} {a b c : K}

def Shape (a b c : K) := a ≠ 0 ∧ b = 5*a^2/8 ∧ c = 3*a^3/32

theorem shape (hc : c ≠ 0) (hp : (a^2-4*b)*(a^3-4*a*b+16*c) = 0)
    (hq : 0 = -4*b*(3*(a^4-8*a^2*b+32*a*c+16*b^2)/128) +
      6*c*(-(a^3-12*a*b-24*c)/16)) : Shape a b c := by
  have hn : a^2-4*b ≠ 0 := by
    intro h
    rw [show b = a^2/4 by linear_combination -h/4] at hq
    apply pow_ne_zero 2 hc
    linear_combination -hq/9
  have he : c = (4*a*b-a^3)/16 := by
    linear_combination (mul_eq_zero.mp hp |>.resolve_left hn)/16
  rw [he] at hq
  have hb : b = 5*a^2/8 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 32*hq/3
  have h' : c = 3*a^3/32 := by rw [he,hb]; ring
  exact ⟨fun hz => hc (by rw [h',hz]; norm_num),hb,h'⟩

theorem from_jet (h : Jet 6 4 7 f T) (hf : f.natDegree ≤ 3) (ht : T.natDegree ≤ 4)
    (hn : f.coeff 3 ≠ 0) : Shape (f.coeff 1) (f.coeff 2) (f.coeff 3) := by
  have h₀ : T.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ := h.recurrence 1 (by decide)
  have h₂ := h.recurrence 2 (by decide)
  have h₃ := h.recurrence 3 (by decide)
  have h₄ := h.recurrence 4 (by decide)
  have h₅ := h.recurrence 5 (by decide)
  have h₆ := h.recurrence 6 (by decide)
  have hF (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have hT (i : ℕ) (hi : 4 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  norm_num [Finset.sum_range_succ,h₀,hF,hT] at h₁ h₂ h₃ h₄ h₅ h₆
  have t₁ : T.coeff 1 = 3*f.coeff 1/2 := by linear_combination h₁/4
  have t₂ : T.coeff 2 = 3*(f.coeff 1^2+4*f.coeff 2)/8 := by
    rw [t₁] at h₂
    linear_combination h₂/8
  have t₃ : T.coeff 3 = -(f.coeff 1^3-12*f.coeff 1*f.coeff 2-24*f.coeff 3)/16 := by
    rw [t₁,t₂] at h₃
    linear_combination h₃/12
  have t₄ : T.coeff 4 = 3*(f.coeff 1^4-8*f.coeff 1^2*f.coeff 2+
      32*f.coeff 1*f.coeff 3+16*f.coeff 2^2)/128 := by
    rw [t₁,t₂,t₃] at h₄
    linear_combination h₄/16
  apply shape hn
  · rw [t₂,t₄] at h₅
    linear_combination 64*h₅/15
  rw [t₃,t₄] at h₆
  linear_combination h₆

open scoped Classical

theorem positions [IsAlgClosed K] (h : Clock 5 4 f S c) (ho : Orbits f L 2 0)
    (hf : f.Monic) (hl : masses L = [2,2,2]) :
    L = rad L^2 ∧ L.roots.toFinset.card = 3 ∧
    Shape ((rad L).coeff 2) ((rad L).coeff 1) ((rad L).coeff 0) := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  have hn : L.roots.toFinset.card = 3 := by
    simpa [masses] using (show (masses L).length = 3 by rw [hl]; rfl)
  have he : L = rad L^2 := by
    have hh := (IsAlgClosed.splits L).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count] at hh
    rw [rad,← Finset.prod_pow]
    refine hh.trans (Finset.prod_congr rfl (fun a ha => ?_))
    have ht : L.roots.count a = 2 := by
      rw [count_roots]
      simpa [hl] using (masses_mem L).mpr ⟨a,ha,rfl⟩
    rw [ht]
  have hd : L.natDegree = 6 := by rw [← masses_total,hl]; rfl
  have hg : (rad L).natDegree = 3 := (rad_degree L).trans hn
  have hp : L.reverse^5 = (rad L).reverse^4*(rad L).reverse^6 := by
    have he' : L.reverse = (rad L).reverse^2 := by
      conv_lhs => rw [he,pow_two,reverse_mul_of_domain]
      rw [pow_two]
    rw [he',← pow_mul,← pow_add]
  obtain ⟨T,hT,hD⟩ := ho.radical_jet h (by decide) (by omega) hm (k := 7) (by decide)
    (by rw [ho.total,hd]) (reverse_origin (rad_monic L)) hp
  have h₃ : (rad L).reverse.coeff 3 ≠ 0 := by
    rw [coeff_reverse,hg,revAt_le (by decide),show 3-3 = 0 by rfl,coeff_zero_eq_eval_zero]
    intro hz
    apply ho.nz
    rw [he,eval_pow,hz,zero_pow (by decide)]
  have ht := from_jet hT ((reverse_natDegree_le _).trans_eq hg) (by omega) h₃
  rw [coeff_reverse,coeff_reverse,coeff_reverse,hg,revAt_le (by decide),revAt_le (by decide),
    revAt_le (by decide)] at ht
  exact ⟨he,hn,ht⟩

end J2.Twelve
