module

public import J2.Residue.FirstVariation

/-! # Linear operations on rational residues with their exact amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {A B U V : K[X]} {u v : K}

/-- The coefficient of Y⁻¹ in U/A at infinity. The representative of the
proper part need not be obtained by a particular division algorithm. -/
def Amplitude (A U : K[X]) (u : K) : Prop :=
  ∃ R : K[X], R.natDegree < A.natDegree ∧
    R.coeff (A.natDegree-1) = u*A.leadingCoeff ∧ A ∣ U-R

theorem NoResidue.amplitude (h : NoResidue A U) : Amplitude A U 0 := by
  obtain ⟨R,hr,hd⟩ := h
  exact ⟨R,by omega,by rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul],hd⟩

namespace Amplitude

theorem small (h : U.natDegree+2 ≤ A.natDegree) : Amplitude A U 0 :=
  NoResidue.amplitude ⟨U,h,by simp⟩

theorem congr (h : Amplitude A U u) (hd : A ∣ V-U) : Amplitude A V u := by
  obtain ⟨R,hr,he,hR⟩ := h
  exact ⟨R,hr,he,by simpa using dvd_add hd hR⟩

theorem unique (h : Amplitude A U u) (k : Amplitude A U v) : u = v := by
  obtain ⟨R,hr,he,hR⟩ := h
  obtain ⟨S,hs,ht,hS⟩ := k
  have hn : A ≠ 0 := by intro e; rw [e,natDegree_zero] at hr; omega
  have hd : A ∣ R-S := by simpa using dvd_sub hS hR
  have hh := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd
    ((natDegree_sub_le ..).trans_lt (max_lt hr hs)))
  rw [hh,ht] at he
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hn) he.symm

theorem sub (h : Amplitude A U u) (k : Amplitude A V v) : Amplitude A (U-V) (u-v) := by
  obtain ⟨R,hr,he,hR⟩ := h
  obtain ⟨S,hs,ht,hS⟩ := k
  refine ⟨R-S,(natDegree_sub_le ..).trans_lt (max_lt hr hs),?_,?_⟩
  · rw [coeff_sub,he,ht,sub_mul]
  rw [sub_sub_sub_comm]; exact dvd_sub hR hS

theorem add (h : Amplitude A U u) (k : Amplitude A V v) : Amplitude A (U+V) (u+v) := by
  obtain ⟨R,hr,he,hR⟩ := h
  obtain ⟨S,hs,ht,hS⟩ := k
  refine ⟨R+S,(natDegree_add_le ..).trans_lt (max_lt hr hs),?_,?_⟩
  · rw [coeff_add,he,ht,add_mul]
  rw [add_sub_add_comm]; exact dvd_add hR hS

theorem scale (h : Amplitude A U u) (c : K) : Amplitude A (C c*U) (c*u) := by
  obtain ⟨R,hr,he,hR⟩ := h
  refine ⟨C c*R,(natDegree_C_mul_le ..).trans_lt hr,?_,?_⟩
  · rw [coeff_C_mul,he,mul_assoc]
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hR _

theorem extend (h : Amplitude A U u) : Amplitude (A^2) (A*U) u := by
  obtain ⟨R,hr,he,hR⟩ := h
  refine ⟨A*R,?_,?_,?_⟩
  · rw [natDegree_pow]
    exact natDegree_mul_le.trans_lt (by omega)
  · rw [natDegree_pow,leadingCoeff_pow,show 2*A.natDegree-1 =
      A.natDegree+(A.natDegree-1) by omega,coeff_mul_add_eq_of_natDegree_le le_rfl
      (show R.natDegree ≤ A.natDegree-1 by omega),coeff_natDegree,he]
    ring
  rw [sq,← mul_sub]
  exact mul_dvd_mul (dvd_refl _) hR

theorem deriv (ha : 2 ≤ A.natDegree) (B : K[X]) :
    Amplitude (A^2) (A*derivative B-derivative A*B) 0 :=
  (NoResidue.differential ha B).amplitude

end Amplitude

end J2.Residue
