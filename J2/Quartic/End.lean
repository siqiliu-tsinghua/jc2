module

public import J2.Quartic.Functional

/-! # Exclusion of the quartic terminal system -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B D H F I G L : Polynomial K} {J : K}

omit [CharZero K] in
set_option maxHeartbeats 1200000 in
theorem top_entry {T W V : Polynomial K} (p : K)
    (ht : T.natDegree ≤ 2) (hw : W.natDegree ≤ 2) (hv : V.natDegree ≤ 1) :
    (combination (canonical p) T W V).coeff 17 = 8*W.coeff 2+V.coeff 1 := by
  have hh : V.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [combination,coeff_add,coeff_add,quad_coeff ht _ _ (by decide),quad_coeff hw _ _ (by decide),
    quad_coeff (show V.natDegree ≤ 2 by omega) _ _ (by decide),hh,zero_mul,zero_add,
    sq (derivative (canonical p)),mul_assoc (2:Polynomial K),sq (canonical p)]
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_product,Finset.sum_range_succ,coeff_derivative,canonical_coeff]
  ring

theorem Terminal.independent (h : Terminal A B J) : ¬ Relation A := by
  obtain ⟨p,hp,rfl⟩ := h.canonical
  rintro ⟨T,W,V,ht,hw,hv,he,hl⟩
  have hf := test_zero p hl
  rw [combination,test_add,test_add,test_square p hv,test_middle p hw,test_double p ht,
    zero_add,add_zero] at hf
  have hz := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 7 hp))
  have hh := coeff_eq_zero_of_natDegree_lt
    (show (combination (Quartic.canonical p) T W V).natDegree < 17 by omega)
  rw [top_entry p ht hw hv,hz,mul_zero,zero_add] at hh
  exact he.elim (fun w => w hz) (fun v => v hh)

theorem Upper.impossible (h : Upper A B D H F I L J) : False := by
  obtain ⟨_,_,_,hc,hr⟩ := h.normalize
  exact hc.independent hr

theorem System.impossible (h : System A B D H F I G L J) : False :=
  h.upper.impossible

end J2.Quartic
