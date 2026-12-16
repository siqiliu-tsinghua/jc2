module

public import J2.FiveSimple.Shape
public import J2.Opposite.Masses
public import J2.GD.Positive.Normalize

/-! # The coefficient ratios of the three simple fivefold orbits -/

@[expose] public section
noncomputable section
namespace J2.FiveSimple
open Polynomial GD Opposite

variable {K : Type*} [Field K] [CharZero K] {f L S T : K[X]} {a b c x y z : K}

theorem positions [IsAlgClosed K] (h : Clock 14 4 f S 1) (ho : Orbits f L 5 1)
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
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet h (by decide) (by omega) hm hs (k := 11) (by decide)
    (by rw [ho.total,hd]) (by decide)
  have hn : L.reverse.coeff 3 ≠ 0 := by
    rw [coeff_reverse,hd,revAt_le (by decide)]
    exact (coeff_zero_eq_eval_zero L).trans_ne ho.nz
  obtain ⟨hu,hv⟩ := from_jet hT ((reverse_natDegree_le L).trans_eq hd) (by omega)
  have he := shape hn hu hv
  rw [coeff_reverse,coeff_reverse,coeff_reverse,hd,revAt_le (by decide),revAt_le (by decide),
    revAt_le (by decide)] at he
  exact ⟨hm,hd,he⟩

end J2.FiveSimple
