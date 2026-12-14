module

public import J2.GD.Jet.FreeOrbit
public import J2.Opposite.Masses
public import J2.GD.Positive.Normalize

/-! # Three simple orbits for the clock of ratio seven fourths -/

@[expose] public section
noncomputable section
namespace J2.GD.OrbitCubic
open Polynomial Opposite

variable {K : Type*} [Field K] [CharZero K] {f L S T : Polynomial K} {a b c : K}

def Shape (a b c : K) := ∃ w : K, a ≠ 0 ∧ b = a^2*(4*w+5)/24 ∧
  c = a^3*w/24 ∧ 8*w^2-16*w+5 = 0

theorem shape (hc : c ≠ 0) (hp : 5*a^3-24*a*b+96*c = 0)
    (hq : a^2*b-8*b^2+20*a*c = 0) : Shape a b c := by
  have ha : a ≠ 0 := by intro h; subst a; norm_num [hc] at hp
  let w := 24*c/a^3
  have he : c = a^3*w/24 := by unfold w; field_simp
  have hb : b = a^2*(4*w+5)/24 := by
    apply mul_left_cancel₀ ha
    linear_combination -hp/24+4*he
  refine ⟨w,ha,hb,he,?_⟩
  rw [hb,he] at hq
  apply mul_left_cancel₀ (pow_ne_zero 4 ha)
  linear_combination -36*hq

theorem from_jet (h : Jet 3 4 5 f T) (hf : f.natDegree ≤ 3) (ht : T.natDegree ≤ 2)
    (hn : f.coeff 3 ≠ 0) : Shape (f.coeff 1) (f.coeff 2) (f.coeff 3) := by
  have h₀ : T.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ := h.recurrence 1 (by decide)
  have h₂ := h.recurrence 2 (by decide)
  have h₃ := h.recurrence 3 (by decide)
  have h₄ := h.recurrence 4 (by decide)
  have hF (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have hT (i : ℕ) (hi : 2 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  norm_num [Finset.sum_range_succ,h₀,hF,hT] at h₁ h₂ h₃ h₄
  have t₁ : T.coeff 1 = 3*f.coeff 1/4 := by linear_combination h₁/4
  rw [t₁] at h₂ h₃ h₄
  have t₂ : T.coeff 2 = -3*f.coeff 1^2/32+3*f.coeff 2/4 := by linear_combination h₂/8
  rw [t₂] at h₃ h₄
  apply shape hn
  · linear_combination -32*h₃/3
  · linear_combination -16*h₄/3

theorem positions [IsAlgClosed K] (h : Clock 7 4 f S c) (ho : Orbits f L 4 0)
    (hf : f.Monic) (hl : masses L = [1,1,1]) :
    L.Monic ∧ L.natDegree = 3 ∧ Shape (L.coeff 2) (L.coeff 1) (L.coeff 0) := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  have hd : L.natDegree = 3 := by rw [← masses_total,hl]; rfl
  have hs : L.Separable := by
    classical
    apply (nodup_roots_iff_of_splits ho.ne (IsAlgClosed.splits _)).mp
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hh
    have ht := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega :
      0 < L.rootMultiplicity z),rfl⟩
    simp [hl] at ht
    omega
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet h (by decide) (by omega) hm hs (k := 5) (by decide)
    (by rw [ho.total,hd]) (by decide)
  have hn : L.reverse.coeff 3 ≠ 0 := by
    rw [coeff_reverse,hd,revAt_le (by decide)]
    exact (coeff_zero_eq_eval_zero L).trans_ne ho.nz
  have he := from_jet hT ((reverse_natDegree_le L).trans_eq hd) (by omega) hn
  rw [coeff_reverse,coeff_reverse,coeff_reverse,hd,revAt_le (by decide),revAt_le (by decide),
    revAt_le (by decide)] at he
  exact ⟨hm,hd,he⟩

end J2.GD.OrbitCubic
