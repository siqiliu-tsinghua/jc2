module

public import J2.Fifteen378.Angles
public import J2.GD.Jet.FreeOrbit

/-! # Reconstruction of the five cubic orbit positions from the clock -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {f A l₀ : K[X]}

open GD Opposite

def quintic (z : K) : K[X] := C 1*X^5+C (18*z)*X^4+C (144*z^2)*X^3+
  C (576*z^3)*X^2+C (1080*z^4)*X^1+C (432*z^5)*X^0

variable [CharZero K]

theorem jet_quintic (h : Jet 3 2 8 f l₀.reverse) (hf : f.natDegree ≤ 3)
    (hd : l₀.natDegree = 5) (hn : l₀.reverse.coeff 5 ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ l₀ = quintic z := by
  let g := l₀.reverse
  change Jet 3 2 8 f g at h
  have hg : g.natDegree ≤ 5 := (reverse_natDegree_le _).trans_eq hd
  let a := f.coeff 1
  let t := (f.coeff 2-a^2/4)/2
  let r := f.coeff 3-a*t
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ : f.coeff 1 = a := rfl
  have h₂ : f.coeff 2 = 2*t+a^2/4 := by unfold t; ring
  have h₃ : f.coeff 3 = r+a*t := (sub_add_cancel ..).symm
  have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f7 : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have v1 : g.coeff 1 = 3*a/2 := by
    have he := h.recurrence 1 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁] at he
    linear_combination he/2
  have v2 : g.coeff 2 = 3*(a^2+4*t)/4 := by
    have he := h.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,v1] at he
    linear_combination he/4
  have v3 : g.coeff 3 = (a^3+24*a*t+12*r)/8 := by
    have he := h.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2] at he
    linear_combination he/6
  have v4 : g.coeff 4 = 3*(a^2*t+a*r+2*t^2)/4 := by
    have he := h.recurrence 4 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,f4] at he
    linear_combination he/8
  have v5 : g.coeff 5 = 3*t*(a*t+2*r)/4 := by
    have he := h.recurrence 5 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,f4,f5] at he
    linear_combination he/10
  have v6 : g.coeff 6 = (3*r^2-4*t^3)/8 := by
    have he := h.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,v5,f4,f5,f6] at he
    linear_combination he/12
  have v7 : g.coeff 7 = -3*r*(a*r+4*t^2)/16 := by
    have he := h.recurrence 7 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,v5,v6,f4,f5,f6,f7] at he
    linear_combination he/14
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 6)] at v6
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 7)] at v7
  have ht : t ≠ 0 := by
    intro e
    exact hn (by rw [v5,e]; ring)
  have hr : r ≠ 0 := by
    intro e
    rw [e] at v6
    apply ht
    apply eq_zero_of_pow_eq_zero (n := 3)
    linear_combination 2*v6
  have hv : a*r+4*t^2 = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination 16*v7/3
  have ha : a*t+3*r = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination t*hv-8*v6
  have ht₁ : t = a^2/12 := by
    apply mul_left_cancel₀ ht
    linear_combination hv/4 - a*ha/12
  have hr₁ : r = -a^3/36 := by
    rw [ht₁] at ha
    linear_combination ha/3
  refine ⟨a/12,div_ne_zero (fun e => ht (by rw [ht₁,e]; ring)) (by norm_num),?_⟩
  ext n
  simp only [quintic,coeff_add,coeff_C_mul_X_pow]
  by_cases hh : n ≤ 5
  · dsimp [g] at v1 v2 v3 v4 v5 h₀
    interval_cases n
    · have he := v5
      rw [coeff_reverse,hd,revAt_le (by decide),ht₁,hr₁] at he
      norm_num
      linear_combination he
    · have he := v4
      rw [coeff_reverse,hd,revAt_le (by decide),ht₁,hr₁] at he
      norm_num
      linear_combination he
    · have he := v3
      rw [coeff_reverse,hd,revAt_le (by decide),ht₁,hr₁] at he
      norm_num
      linear_combination he
    · have he := v2
      rw [coeff_reverse,hd,revAt_le (by decide),ht₁] at he
      norm_num
      linear_combination he
    · have he := v1
      rw [coeff_reverse,hd,revAt_le (by decide)] at he
      norm_num
      linear_combination he
    · rw [coeff_reverse,hd,revAt_le (by decide)] at h₀
      norm_num
      exact h₀
  rw [coeff_eq_zero_of_natDegree_lt (by omega : l₀.natDegree < n)]
  split_ifs <;> first | omega | ring

open scoped Classical in
theorem positions [IsAlgClosed K] (h : Clock 10 6 f A 1) (ho : Orbits f l₀ 3 0)
    (hf : f.Monic) (hl : masses l₀ = [1,1,1,1,1]) :
    ∃ z : K, z ≠ 0 ∧ l₀ = quintic z := by
  have hc : Clock 5 3 f (C 2*A) 1 := by
    refine ⟨by decide,by decide,h.nz,one_ne_zero,?_⟩
    rw [derivative_C_mul,map_ofNat]
    have he := h.eqn
    norm_num at he ⊢
    linear_combination he
  have hm : l₀.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  have hd : l₀.natDegree = 5 := by rw [← masses_total,hl]; rfl
  have hs : l₀.Separable := by
    apply (nodup_roots_iff_of_splits ho.ne (IsAlgClosed.splits _)).mp
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hh
    have ht := (masses_mem l₀).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega :
      0 < l₀.rootMultiplicity z),rfl⟩
    simp [hl] at ht
    omega
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet hc (by decide) (by omega) hm hs (k := 8) (by decide)
    (by rw [ho.total,hd]) (by decide)
  apply jet_quintic (f := T) ⟨by decide,hT.value,hT.base,by
    rw [← neg_sub]; exact dvd_neg.mpr hT.agree⟩ (by omega) hd
  rw [coeff_reverse,hd,revAt_le (by decide)]
  exact (coeff_zero_eq_eval_zero l₀).trans_ne ho.nz

end J2.Fifteen378
