module

public import J2.LogBlock.Restrict
public import J2.Good.IntegralJet

/-! # Rescaling a monic polynomial with integral coefficients -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] {P Q U V A B : R[X]} {a b c : R} {i j e n : ℕ}

open Good

structure Scale (a : R) (P U : R[X]) : Prop where
  monic : U.Monic
  size : U.natDegree = P.natDegree
  law : stretch a P = C (a^P.natDegree)*U

theorem Scale.coeff [IsDomain R] (h : Scale a P U) (ha : a ≠ 0) (i : ℕ) :
    P.coeff i = a^(P.natDegree-i)*U.coeff i := by
  by_cases hi : i ≤ P.natDegree
  · have he := congrArg (fun f => Polynomial.coeff f i) h.law
    rw [stretch_coeff,coeff_C_mul,← Nat.sub_add_cancel hi,pow_add] at he
    apply mul_right_cancel₀ (pow_ne_zero i ha)
    rw [he,mul_right_comm]
  rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),
    coeff_eq_zero_of_natDegree_lt (h.size.trans_lt (not_le.mp hi)),mul_zero]

theorem Scale.build [Nontrivial R] (hp : P.Monic) (v : ℕ → R)
    (h : ∀ i, P.coeff i = a^(P.natDegree-i)*v i) : ∃ U, Scale a P U ∧ ∀ i, U.coeff i = v i := by
  let U := ∑ i ∈ Finset.range (P.natDegree+1), C (v i)*X^i
  have he (i : ℕ) : U.coeff i = v i := by
    by_cases hi : i ≤ P.natDegree
    · unfold U
      rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i
        (Finset.mem_range.mpr (by omega))]
      · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
      intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
    have hz := h i
    rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),Nat.sub_eq_zero_of_le (by omega),
      pow_zero,one_mul] at hz
    rw [← hz]
    unfold U
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul_X_pow,ite_eq_right (by have := Finset.mem_range.mp hj;omega)]
  have hd : U.natDegree ≤ P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hz := h i
    rw [Nat.sub_eq_zero_of_le hi.le,pow_zero,one_mul] at hz
    rw [he,← hz,coeff_eq_zero_of_natDegree_lt hi]
  have hu : U.coeff P.natDegree = 1 := by
    have hz := h P.natDegree
    rw [coeff_natDegree,hp,Nat.sub_self,pow_zero,one_mul] at hz
    exact (he _).trans hz.symm
  have hh := natDegree_eq_of_le_of_coeff_ne_zero hd (hu.trans_ne one_ne_zero)
  refine ⟨U,⟨by rw [Monic,← coeff_natDegree,hh,hu],hh,?_⟩,he⟩
  ext i
  rw [stretch_coeff,coeff_C_mul]
  by_cases hi : i ≤ P.natDegree
  · rw [h,he,mul_right_comm,← pow_add,Nat.sub_add_cancel hi]
  rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hi)),mul_zero,zero_mul]

theorem var_scale (a : R) : stretch a X = C a*X := X_comp
theorem const_scale (a b : R) : stretch a (C b) = C b := C_comp
theorem deriv_scale (a : R) (p : R[X]) :
    derivative (stretch a p) = C a * stretch a (derivative p) := by
  change derivative (p.comp _) = C a * (derivative p).comp _
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one]

theorem density_scale (he : e ≤ 1) (a : R) (P Q : R[X]) :
    C a*stretch a (density e P Q) = C a^e*density e (stretch a P) (stretch a Q) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
    simp only [density,map_add,map_mul,map_sub,var_scale,map_ofNat,
      deriv_scale,Nat.cast_one,Nat.cast_zero,map_zero,map_one,pow_one,pow_zero] <;> ring

theorem Block.scale [IsDomain R] (h : Block e P Q b U)
    (ha : a ≠ 0) (hp : Scale a P A) (hq : Scale a Q B)
    (hb : a*b = a^(e+(P.natDegree+Q.natDegree))*c) :
    Block e A B c (stretch a U) := by
  refine ⟨h.marker,hp.monic,hq.monic,?_,?_⟩
  · have hc := h.regular.map (stretch a)
    apply hc.of_isCoprime_of_dvd_left
    unfold product
    rw [map_mul,map_pow,var_scale,map_mul,hp.law,hq.law,mul_pow]
    refine ⟨C a^e*C (a^P.natDegree)*C (a^Q.natDegree),?_⟩
    ring
  have he := density_scale h.marker a P Q
  rw [h.equation,map_mul,const_scale,hp.law,hq.law] at he
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (e+(P.natDegree+Q.natDegree)) ha))
  rw [← mul_assoc (C _) (C _),← map_mul,show a^(e+(P.natDegree+Q.natDegree))*(5*c) = a*(5*b) by linear_combination -5*hb,
    map_mul C a,mul_assoc,he]
  simp only [density,derivative_C_mul]
  simp only [pow_add,map_mul,map_pow]
  ring

end J2.LogBlock
