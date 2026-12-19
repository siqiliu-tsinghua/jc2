module

public import J2.ThreeEightyFour.AtlasPrime
public import J2.AxisFour.Division

/-! # Degree descent for the two monic angular pairs -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H : K[X]} {p q m n : ℕ}

/-- A first quotient at infinity, followed by two polynomial remainders. -/
structure Blocks (q : ℕ) (A D L f U V H : K[X]) : Prop extends Apex q A D where
  range : q = 6 ∨ q = 7
  dl : L.natDegree = q
  df : f.natDegree < q
  dv : V.natDegree < 2*q
  first : A = L^2 + f
  second : 2*D = 2*L^3+3*L*f+V
  square : U = 4*L*V-3*f^2
  next : H = -9*f*U-8*V^2

theorem Apex.blocks (h : Apex q A D) (hq : q = 6 ∨ q = 7) :
    ∃ L f U V H, Blocks q A D L f U V H := by
  have hh : (D^2-A^3-C (0:K)*A).natDegree < 5*q := by
    rw [map_zero,zero_mul,sub_zero,show D^2-A^3 = -(A^3-D^2) by ring,natDegree_neg]
    exact h.gap.trans_lt (by omega)
  obtain ⟨L,f,dl,df,ha,hr⟩ :=
    AxisFour.division_with_remainder h.da h.dd (by omega) hh
  let V := 2*(D-A*L)-L*f
  have hv : V.natDegree < 2*q := by
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    exact max_lt (natDegree_mul_le.trans_lt (by rw [natDegree_ofNat]; omega))
      (natDegree_mul_le.trans_lt (by omega))
  refine ⟨L,f,4*L*V-3*f^2,V,_,h,hq,dl,df,hv,ha,?_,rfl,rfl⟩
  dsimp only [V]
  rw [ha]
  ring

namespace Blocks

theorem identities (h : Blocks q A D L f U V H) :
    (4*L^3+6*L*f+V)*V = 3*L^2*f^2+4*f^3-4*(A^3-D^2) ∧
    (2*L^2+3*f)*U = -f^3-2*V^2-8*(A^3-D^2) ∧
    (4*f^3-6*f*U-H)*H = 4*U^3-3*f^2*U^2+256*V^2*(A^3-D^2) := by
  have he : (4*L^3+6*L*f+V)*V = 3*L^2*f^2+4*f^3-4*(A^3-D^2) := by
    rw [h.first]
    linear_combination -(2*D+(2*L^3+3*L*f+V))*h.second
  have hg : (2*L^2+3*f)*U = -f^3-2*V^2-8*(A^3-D^2) := by
    rw [h.square]
    linear_combination 2*he
  refine ⟨he,hg,?_⟩
  rw [h.next]
  linear_combination -32*V^2*hg - (4*U*(U+3*f^2+4*L*V))*h.square

theorem f_ne (h : Blocks q A D L f U V H) : f ≠ 0 := by
  intro hh
  have hz := h.za
  have hs := h.sa
  rw [h.first,hh,add_zero,pow_two,coeff_zero_eq_eval_zero,eval_mul,mul_self_eq_zero,
    ← coeff_zero_eq_eval_zero] at hz
  rw [h.first,hh,add_zero,pow_two,TwoRoots.coeff_one_mul,hz] at hs
  simp at hs

variable [CharP K p]

theorem scalar {n : ℕ} (hn : 0 < n) (hp : n < p) : (n:K[X]) ≠ 0 := by
  rw [← map_natCast C]
  exact C_ne_zero.mpr (Good.natCast_nonzero hn hp)

theorem sizes (h : Blocks q A D L f U V H) (hp : 40 < p) :
    V ≠ 0 ∧ V.natDegree+q = 2*f.natDegree ∧ U ≠ 0 ∧ U.natDegree+2*q = 3*f.natDegree := by
  have h2 : (2:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (scalar (K := K) (n := 2) (by decide) (by omega : 2 < p))
  have h3 : (3:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (scalar (K := K) (n := 3) (by decide) (by omega : 3 < p))
  have h4 := pow_ne_zero 2 h2
  rw [show (2:K[X])^2 = 4 by norm_num] at h4
  have hq := h.range
  have dl := h.dl
  have df := h.df
  have dv := h.dv
  have hw := h.gap
  have nl := ne_zero_of_natDegree_gt (show 0 < L.natDegree by omega)
  have nf := h.f_ne
  obtain ⟨he,hg,_⟩ := h.identities
  have hv : (3*L^2*f^2+4*f^3-4*(A^3-D^2)).natDegree = 2*q+2*f.natDegree := by
    have h₀ : (3*L^2*f^2).natDegree = 2*q+2*f.natDegree := by
      rw [natDegree_mul (mul_ne_zero h3 (pow_ne_zero 2 nl)) (pow_ne_zero 2 nf),
        natDegree_mul h3 (pow_ne_zero 2 nl),natDegree_ofNat,natDegree_pow,natDegree_pow]; omega
    have h₁ : (4*f^3).natDegree ≤ 3*f.natDegree :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat,natDegree_pow]; omega)
    have h₂ : (4*(A^3-D^2)).natDegree ≤ q+2 :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
    rw [add_sub_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_sub_le ..).trans_lt (by omega)),h₀]
  rw [← he] at hv
  have hp₁ : (4*L^3+6*L*f+V).natDegree = 3*q := by
    have h₀ : (4*L^3).natDegree = 3*q := by
      rw [natDegree_mul h4 (pow_ne_zero 3 nl),natDegree_ofNat,natDegree_pow]; omega
    have h₁ : (6*L*f).natDegree < 3*q := by
      exact natDegree_mul_le.trans_lt (by
        have h' := natDegree_mul_le (p := (6:K[X])) (q := L)
        rw [natDegree_ofNat] at h'; omega)
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt
      ((natDegree_add_le ..).trans_lt (by omega)),h₀]
  have nv := right_ne_zero_of_mul (ne_zero_of_natDegree_gt (show
    0 < ((4*L^3+6*L*f+V)*V).natDegree by omega))
  rw [natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by omega)) nv] at hv
  have hu : (-f^3-2*V^2-8*(A^3-D^2)).natDegree = 3*f.natDegree := by
    have h₁ : (2*V^2).natDegree ≤ 2*V.natDegree :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat,natDegree_pow]; omega)
    have h₂ : (8*(A^3-D^2)).natDegree ≤ q+2 :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
    rw [sub_sub,natDegree_sub_eq_left_of_natDegree_lt ((natDegree_add_le ..).trans_lt
      (by rw [natDegree_neg,natDegree_pow]; omega)),natDegree_neg,natDegree_pow]
  rw [← hg] at hu
  have hp₂ : (2*L^2+3*f).natDegree = 2*q := by
    have h₀ : (2*L^2).natDegree = 2*q := by
      rw [natDegree_mul h2 (pow_ne_zero 2 nl),natDegree_ofNat,natDegree_pow]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt (natDegree_mul_le.trans_lt
      (by rw [natDegree_ofNat]; omega)),h₀]
  have nu := right_ne_zero_of_mul (ne_zero_of_natDegree_gt (show
    0 < ((2*L^2+3*f)*U).natDegree by omega))
  rw [natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by omega)) nu] at hu
  exact ⟨nv,by omega,nu,by omega⟩

end Blocks

end J2.ThreeEightyFour.Atlas
