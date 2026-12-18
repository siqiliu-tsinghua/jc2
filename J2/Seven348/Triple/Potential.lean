module

public import J2.Seven348.Triple.Infinity

/-! # The potential is fixed by two scalars and the cubic roots -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

open GD

variable [CharP K 17] {x t v : K}

def potential (U : K[X]) := 13*U

theorem four_potential (U : K[X]) : 4*potential U = U := by
  have hz : (17:K[X]) = 0 := by
    rw [← map_ofNat C (n := 17),show (17:K) = 0 from CharP.cast_eq_zero _ 17,map_zero]
  unfold potential
  linear_combination 3*U*hz

theorem Datum.potential_value (f : Datum T M U B c) (hz : T.eval z = 0)
    (he : M.coeff 2-T.coeff 2 = 1) :
    (derivative T).eval z*(potential U).eval z = c := by
  have p := f.localAt z hz
  have hh := p.first
  rw [twoFactor] at hh
  simp only [eval_sub,eval_mul,eval_natCast,hz,mul_zero,zero_mul] at hh
  have hr := (f.localAt z hz).difference he
  rw [potential,eval_mul,eval_ofNat]
  have hp : (17:K) = 0 := CharP.cast_eq_zero _ 17
  apply mul_left_cancel₀ p.unit
  push_cast at hh
  linear_combination 8*hh+5*(derivative T).eval z*M.eval z*U.eval z*hp-c*M.eval z*hp

theorem Datum.remainder (f : Datum T M U B c) :
    ∃ k : K, (potential U-C k*(T*headPart T M)).natDegree ≤ 3 := by
  let k := (potential U).coeff 15
  have hu : (potential U).natDegree ≤ 15 := by
    rw [potential,← map_ofNat C (n := 13)]
    exact (natDegree_C_mul_le ..).trans f.first
  have hr := head_le f.degree f.size
  have hv := natDegree_mul_le (p := T) (q := headPart T M)
  rw [f.degree] at hv
  refine ⟨k,factor_drop f.monic f.mother f.degree f.size ?_ ?_⟩
  · apply GD.degree_drop _ _ (by decide : 0 < 15)
    · exact (natDegree_sub_le ..).trans (max_le hu ((natDegree_C_mul_le ..).trans (by omega)))
    rw [coeff_sub,coeff_C_mul,head_coeff f.monic f.mother f.degree f.size,mul_one]
    exact sub_self _
  rw [factor_sub,twoFactor_scale,potential,← map_ofNat C (n := 13),twoFactor_scale]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans f.low)
    ((natDegree_C_mul_le ..).trans (head_low f.degree f.size)))

theorem Datum.potential_form (f : Datum T M U B c) (he : M = T+square v)
    (ha : M.coeff 2-T.coeff 2 = 1) :
    ∃ k d : K, potential U = C c*square v^5+T*(C k*headPart T M+C d-C c*((square v^5)/ₘ T)) := by
  obtain ⟨k,hk⟩ := f.remainder
  let L := square v^5%ₘ T
  have hl : L.natDegree ≤ 3 := (natDegree_modByMonic_le _ f.monic).trans f.degree.le
  obtain ⟨d,hd⟩ := f.points.constant f.monic f.degree (U := potential U-C k*(T*headPart T M)-C c*L)
    ((natDegree_sub_le ..).trans (max_le hk ((natDegree_C_mul_le ..).trans hl))) (by
      intro z hz
      have hv : L.eval z = (M.eval z)^5 := by
        have h := congrArg (Polynomial.eval z) (modByMonic_add_div (square v^5) T)
        rw [he,eval_add,hz,zero_add]
        simpa only [eval_add,eval_mul,hz,zero_mul,add_zero,eval_pow] using h
      simp only [eval_sub,eval_mul,hz,zero_mul,mul_zero,sub_zero,eval_C,hv]
      have hh := f.localAt z hz
      obtain ⟨_,_,_,w,_⟩ := hh.shape
      apply mul_left_cancel₀ (show (derivative T).eval z ≠ 0 by rw [w.simple]; exact w.unit)
      rw [mul_sub,f.potential_value hz ha,mul_left_comm,hh.difference ha,mul_one,sub_self,mul_zero])
  refine ⟨k,d,?_⟩
  unfold L at hd
  linear_combination hd + C c*(modByMonic_add_div (square v^5) T)

end J2.Seven348.Triple
