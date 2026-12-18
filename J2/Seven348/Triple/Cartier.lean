module

public import J2.Seven348.Triple.Mother
public import J2.GD.Flux.Top

/-! # The reduced auxiliary factor and the first divided derivative -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K O : Type*} [Field K] [CharP K 17] [CommRing O] [IsDomain O] [CharZero O]
    {T M G W F : K[X]} {A B D : Polynomial O} {a : O} {c : K}

omit [IsDomain O] [CharZero O] [CharP K 17] in
theorem ClockData.map (d : ClockData A B D a) (φ : O →+* K) :
    ClockData (A.map φ) (B.map φ) (D.map φ) (φ a) := by
  refine ⟨d.monic.map _,d.mother.map _,d.aux.map _,(d.monic.natDegree_map _).trans d.degree,
    (d.mother.natDegree_map _).trans d.size,(d.aux.natDegree_map _).trans d.width,?_⟩
  simpa only [Polynomial.map_sub,Polynomial.map_mul,← derivative_map,Polynomial.map_ofNat,map_C]
    using congrArg (Polynomial.map φ) d.eqn

theorem vanish_low (hm : M.Monic) (hd : M.natDegree = 3)
    (hw : W.natDegree < 12) (he : derivative M*W+4*M*derivative W = 0) : W = 0 := by
  have hz : GD.radial M*W+4*(M*GD.radial W) = 0 := by
    unfold GD.radial
    linear_combination X*he
  have hc := congrArg (fun p : K[X] => p.coeff (M.natDegree+W.natDegree)) hz
  rw [coeff_add,coeff_ofNat_mul,coeff_zero,coeff_mul_add_eq_of_natDegree_le (GD.radial_le _) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (GD.radial_le _),GD.radial_coeff,GD.radial_coeff,
    coeff_natDegree,coeff_natDegree,hm.leadingCoeff,hd] at hc
  have hn : ((3:K)+4*W.natDegree) ≠ 0 := by
    suffices ((↑(3+4*W.natDegree:ℕ)):K) ≠ 0 by push_cast at this; exact this
    rw [Ne,CharP.cast_eq_zero_iff _ 17]
    omega
  by_contra hh
  apply mul_ne_zero hn (leadingCoeff_ne_zero.mpr hh)
  push_cast at hc
  linear_combination hc

theorem ClockData.fourth (d : ClockData T M G 0) : G = M^4 := by
  have hu : (17:K[X]) = 0 := by
    rw [← map_ofNat C (n := 17),show (17:K) = 0 from CharP.cast_eq_zero _ 17,map_zero]
  have he := d.eqn
  rw [hu,map_zero] at he
  apply sub_eq_zero.mp
  apply vanish_low d.mother d.size
  · have hg : (M^4).natDegree = 12 := by rw [natDegree_pow,d.size]
    apply GD.degree_drop _ _ (by decide : 0 < 12)
    · exact (natDegree_sub_le ..).trans (by rw [d.width,hg]; exact le_rfl)
    rw [coeff_sub,← d.width,coeff_natDegree,d.aux.leadingCoeff,d.width,← hg,
      coeff_natDegree,(d.mother.pow 4).leadingCoeff,sub_self]
  apply mul_left_cancel₀ d.monic.ne_zero
  rw [map_sub,derivative_pow,map_natCast]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  linear_combination -he-T*M^4*derivative M*hu

section
omit [CharP K 17]

theorem ClockData.integrate (d : ClockData A B D (17*a)) :
    let F := B*D^4-A^17
    ∃ W : Polynomial O, A*W = derivative A*F-C a*D^3 ∧ 2*F.coeff 34 = W.coeff 33 := by
  let F := B*D^4-A^17
  let H := derivative A*F-C a*D^3
  have hh : A*derivative F = 17*H := by
    unfold H F
    have he := d.eqn
    rw [map_mul,map_ofNat] at he
    rw [map_sub,derivative_mul,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    linear_combination -D^3*he
  have ht := congrArg (fun U => U /ₘ A) hh
  rw [mul_divByMonic_cancel_left _ d.monic,← map_ofNat C (n := 17),← smul_eq_C_mul,
    smul_divByMonic,smul_eq_C_mul,map_ofNat] at ht
  refine ⟨H /ₘ A,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (17:Polynomial O) ≠ 0)
    rw [mul_left_comm,← ht,hh]
  have hc := congrArg (fun p : Polynomial O => p.coeff 33) ht
  rw [coeff_derivative,coeff_ofNat_mul] at hc
  apply mul_left_cancel₀ (by norm_num : (17:O) ≠ 0)
  norm_num at hc
  linear_combination hc

end

end J2.Seven348.Triple
