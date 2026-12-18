module

public import J2.Integral364.Normal
public import J2.Integral364.NoLow

/-! # Reduction of the proper quotient at a monic pair -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem whole (hd : A.natDegree = n) (hm : A.Monic)
    (hl : ∀ i < n, A.coeff i ∈ R) : ∃ F, RedPoly R A F ∧ F.natDegree = n ∧ F.Monic := by
  have hc : A.coeff n = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  obtain ⟨F,hf⟩ := RedPoly.of_integral (A := R) (f := A) (by
    intro i
    rcases lt_trichotomy i n with hi|rfl|hi
    · exact hl _ hi
    · rw [hc]; exact R.one_mem
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact R.zero_mem)
  have ht := (hf.coeff n).eq (Red.one _) hc
  have he := le_antisymm (hf.degree hd.le) (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  exact ⟨F,hf,he,by rw [Monic,leadingCoeff,he,ht]⟩

theorem reduced_rem (ha : RedPoly R A F) (hb : RedPoly R B G) (hm : A.Monic)
    (hd : W.natDegree < A.natDegree) (hw : A ∣ B-W) : RedPoly R W (G %ₘ F) := by
  have hx : B %ₘ A = W := (modByMonic_eq_of_dvd_sub hm hw).trans
    ((modByMonic_eq_self_iff hm).mpr (degree_lt_degree hd))
  obtain ⟨U,rfl,rfl⟩ := ha
  obtain ⟨V,rfl,rfl⟩ := hb
  have hu := (Function.Injective.monic_map_iff R.subtype_injective).mpr hm
  exact ⟨V %ₘ U,(map_modByMonic _ hu).trans hx,map_modByMonic _ hu⟩

end J2.Integral364
