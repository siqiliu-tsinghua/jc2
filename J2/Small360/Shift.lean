module

public import J2.Small360.Child

/-! # Translation to the true centre of a triple -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L : K} {b : ℕ}
variable {t w : K}
open Poles.Square

theorem reduce_terminal (h : EndForm 2 3 3 b A B u L) (hu : u ≠ 0)
    (hn : L ≠ 0) (hb : b = 1 ∨ b = 2) :
    ∃ t : K, (b = 2 → t = 0) ∧
      EndForm 2 3 3 2 (A.comp (X+C t)) (B.comp (X+C t)) u L := by
  rcases hb with rfl|rfl
  · let t := -A.coeff 5/(6*u^2)
    have ha : A.natDegree = 6 := h.da
    have hp : A.coeff 6 = u^2 := h.leadA
    have hv : (A.comp (X+C t)).coeff 5 = 0 := by
      conv_lhs => arg 1; arg 1; rw [A.as_sum_range_C_mul_X_pow,ha]
      norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_add,coeff_C_mul,
        coeff_X,coeff_X_add_C_pow,Nat.choose,t,-map_pow]
      rw [hp]
      field_simp
      ring
    refine ⟨t,fun h => by contradiction,parity (b := 1) ?_ hn hv⟩
    refine ⟨by rw [natDegree_comp,natDegree_X_add_C,mul_one,h.da],
      by rw [natDegree_comp,natDegree_X_add_C,mul_one,h.db],
      (shift_top h.da.le _).trans h.leadA,(shift_top h.db.le _).trans h.leadB,
      fun _ _ h => (h (one_dvd _)).elim,fun _ _ h => (h (one_dvd _)).elim,?_⟩
    have hh := congrArg (fun p => p.comp (X+C t)) h.eqn
    norm_num [derivative_comp,mul_comp,sub_comp] at hh ⊢
    exact hh
  exact ⟨0,fun _ => rfl,by simpa using h⟩

omit [CharZero K] in
theorem amp_shift (h : Amplitude A B w) (t : K) :
    Amplitude (A.comp (X+C t)) (B.comp (X+C t)) w := by
  obtain ⟨R,hr,hd,hv⟩ := h
  obtain ⟨T,ht⟩ := hv
  refine ⟨R.comp (X+C t),?_,?_,T.comp (X+C t),by rw [← sub_comp,ht,mul_comp]⟩
  · rwa [natDegree_comp,natDegree_comp,natDegree_X_add_C,mul_one,mul_one]
  rw [natDegree_comp,natDegree_X_add_C,mul_one,shift_top (by omega : R.natDegree ≤ A.natDegree-1),
    hd,leadingCoeff_comp (by simp),(monic_X_add_C _).leadingCoeff,one_pow,mul_one]

omit [CharZero K] in
theorem amp_term {m : ℕ} (h : Amplitude A B w) (ha : A.natDegree = m) :
    ∃ R, R.degree < ↑m ∧ R.coeff (m-1) = w*A.coeff m ∧ A ∣ B-R := by
  obtain ⟨R,hr,hd,hv⟩ := h
  refine ⟨R,degree_le_natDegree.trans_lt (by exact_mod_cast hr.trans_eq ha),?_,hv⟩
  rw [← ha,coeff_natDegree,hd]

theorem triple_law (h : EndForm 2 3 3 b A B u L) (hu : u ≠ 0)
    (hn : L ≠ 0) (hb : b = 1 ∨ b = 2) (hw : Amplitude A B w) :
    196*w^7*u^3 = 3*L^2 := by
  obtain ⟨t,_,ht⟩ := reduce_terminal h hu hn hb
  obtain ⟨R,hR,h₅,hv⟩ := amp_term (amp_shift hw t) (m := 6) ht.da
  exact ht.triple hu hn hR h₅ hv

end J2.Small360
