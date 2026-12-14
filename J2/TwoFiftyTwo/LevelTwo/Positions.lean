module

public import J2.TwoFiftyTwo.LevelTwo.Cubic
public import J2.GD.Jet.FreeOrbit
public import J2.Opposite.Masses
public import J2.GD.Positive.Normalize

/-! # The clock fixes the three nonzero orbits at slope eight thirds -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo
open Polynomial Opposite

variable {K : Type*} [Field K] [CharZero K] {f L S : Polynomial K} {a c z t : K}

def cubic (a : K) : K[X] :=
  X^3+C a*X^2+C (5*a^2/12)*X+C (a^3/18)

theorem positions [IsAlgClosed K] (h : Clock 10 4 f S c) (ho : Orbits f L 3 1)
    (hf : f.Monic) (hl : masses L = [1,1,1]) : ∃ a : K, a ≠ 0 ∧ L = cubic a := by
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
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet h (by decide) (by omega) hm hs (k := 8) (by decide)
    (by rw [ho.total,hd]) (by decide)
  have hn : L.reverse.coeff 3 ≠ 0 := by
    rw [coeff_reverse,hd,revAt_le (by decide)]
    exact (coeff_zero_eq_eval_zero L).trans_ne ho.nz
  have he := GD.Jet.cubic_position hT ((reverse_natDegree_le L).trans_eq hd)
    (by omega) hn
  rw [coeff_reverse,coeff_reverse,coeff_reverse,hd,revAt_le (by decide),revAt_le (by decide),
    revAt_le (by decide)] at he
  obtain ⟨h₁,h₂⟩ : L.coeff 1 = 5*L.coeff 2^2/12 ∧ L.coeff 0 = L.coeff 2^3/18 := he
  refine ⟨L.coeff 2,?_,?_⟩
  · intro h₀
    exact ho.nz (by rw [← coeff_zero_eq_eval_zero,h₂,h₀]; ring)
  have hh : L.coeff 3 = 1 := by rw [← hd]; exact hm.coeff_natDegree
  conv_lhs => rw [L.as_sum_range_C_mul_X_pow' (by omega : L.natDegree < 4)]
  simp only [cubic,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,h₁,h₂,hh,map_one,one_mul]
  ring

theorem cubic_root (ha : a ≠ 0) (ht : (cubic a).IsRoot t) : equation (t/a) := by
  simp only [IsRoot,cubic,eval_add,eval_pow,eval_mul,eval_X,eval_C] at ht
  unfold equation
  field_simp
  linear_combination 36*ht

omit [CharZero K] in
theorem derivative_origin (h : Orbits f (cubic a) 3 1) : eval 0 (derivative f) = a^3/18 := by
  rw [h.split,pow_one,derivative_mul,derivative_X]
  simp [cubic]

theorem derivative_ratio (h : Orbits f (cubic a) 3 1) (ha : a ≠ 0)
    (ht : (cubic a).IsRoot t) (hz : z^3 = t) :
    eval z (derivative f) = eval 0 (derivative f)*slope (t/a) := by
  have he : f = X^10+C a*X^7+C (5*a^2/12)*X^4+C (a^3/18)*X := by
    simp only [h.split,cubic,pow_one,map_add,map_mul,map_pow,expand_C,expand_X]
    ring
  rw [derivative_origin h,he]
  simp only [map_add,derivative_C_mul,derivative_pow,derivative_X,eval_add,eval_mul,eval_pow,
    eval_C,eval_X,mul_one]
  norm_num
  rw [show z^9 = t^3 by rw [← hz]; ring,show z^6 = t^2 by rw [← hz]; ring,hz]
  simp only [IsRoot,cubic,eval_add,eval_pow,eval_mul,eval_X,eval_C] at ht
  unfold slope
  field_simp
  linear_combination 2160*ht

end J2.TwoFiftyTwo.LevelTwo
