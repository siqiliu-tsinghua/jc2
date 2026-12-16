module

public import J2.TwinQuint.Series

/-! # Realizing both lists of equations from a normalized pair -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial IntegralAxis Check

variable {K : Type*} [Field K] [CharZero K]
    {A B R S L W N : K[X]} {j s u g : K} {σ : ℕ → K}

open Rows

set_option maxHeartbeats 1000000 in
omit [CharZero K] in
theorem exists_recorded (h : Frame A B R S s u (-1) g j)
    (hd : L.natDegree = 5) (hw : W.natDegree ≤ 4) (hn : N.natDegree ≤ 7) :
    ∃ σ : ℕ → K, Recorded σ A R S L W N s g u := by
  let v : ℕ → K := fun i =>
    if i = 0 then s else if i = 1 then g else if i = 2 then u else
    if i < 6 then R.coeff (i-3) else if i < 17 then A.coeff (i-6) else
    if i < 20 then S.coeff (i-17) else if i < 26 then L.coeff (i-20) else
    if i < 31 then W.coeff (i-26) else if i < 36 then (quotient W).coeff (i-31)
    else (last W N).coeff (i-36)
  refine ⟨fun x => v (decode x),⟨ModelsCoeffs.slots (l := 0) (d := 0) (natDegree_C _).le ?_,
    ModelsCoeffs.slots (l := 1) (d := 0) (natDegree_C _).le ?_,ModelsCoeffs.slots (l := 2) (d := 0) (natDegree_C _).le ?_,
    ModelsCoeffs.slots (l := 3) (d := 2) h.degR.le ?_,ModelsCoeffs.slots (l := 6) (d := 10) h.degA.le ?_,
    ModelsCoeffs.slots (l := 17) (d := 2) h.degS ?_,ModelsCoeffs.slots (l := 20) (d := 5) hd.le ?_,ModelsCoeffs.slots (l := 26) (d := 4) hw ?_,
    ModelsCoeffs.slots (l := 30) (d := 0) (natDegree_C _).le ?_,
    ModelsCoeffs.slots (l := 31) (d := 4) ((natDegree_C_mul_le ..).trans hw) ?_,
    ModelsCoeffs.slots (l := 36) (d := 7) ((natDegree_C_mul_le ..).trans hn) ?_⟩⟩
  all_goals
    intro i hi
    rw [value_label v (by omega)]
    interval_cases i <;> first | rfl | rw [coeff_C_zero]; rfl

namespace Recorded

variable (h : Recorded σ A R S L W N s g u)
include h

theorem base_zero (hf : Frame A B R S s u (-1) g j) (hr : R.coeff 1 = 0)
    (ha : A.Monic) (hl : L.Monic) (hd : L.natDegree = 5) (he : A = L^2+W) :
    Zeroes σ base := by
  unfold base range
  refine Zeroes.append (Zeroes.append (Zeroes.append ?_ ?_) ?_) ?_
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [eval_minus,h.a,← hf.degA,ha.coeff_natDegree]
      simp [Check.eval,value_one]
    · rw [h.r,hr]
    · rw [eval_minus,h.l,← hd,hl.coeff_natDegree]
      simp [Check.eval,value_one]
  · exact h.width_ok.rows fun i hi _ => coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hf.bound (lt_of_lt_of_le (by decide : 10 < 11) hi))
  · exact (h.source_ok hf.third).rows fun _ _ _ => coeff_zero _
  · have hv := h.a.diff ((h.l.prod h.l).plus h.w)
    rw [← pow_two,← he,sub_self] at hv
    exact hv.rows fun _ _ _ => coeff_zero _

theorem extra_zero (hμ : W.coeff 4 ≠ 0)
    (hh : (L^3*N-40*L^2*W^3+5*W^4).natDegree ≤ 10) :
    Zeroes σ extra := by
  unfold extra range
  refine Zeroes.append ?_ ?_
  · have he := h.w.diff (h.μ.prod h.delta)
    rw [quotient,← mul_assoc,← map_mul,mul_inv_cancel₀ hμ,map_one,one_mul,sub_self] at he
    exact he.rows fun _ _ _ => coeff_zero _
  · have hl := h.l.prod h.l
    have hd := h.delta.prod h.delta
    have he := (((h.l.prod hl).prod h.z).diff
      ((hl.prod (h.delta.prod hd)).scalar 8)).plus (h.μ.prod (hd.prod hd))
    have hv : ModelsCoeffs σ remainder
        (L^3*last W N-8*L^2*quotient W^3+C (W.coeff 4)*quotient W^4) := by
      convert he using 1
      · rfl
      norm_num [map_ofNat];ring
    exact hv.rows fun i hi _ => coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (divided hμ hh) (lt_of_lt_of_le (by decide : 10 < 11) hi))

omit [CharZero K] in
theorem coeff (i : ℕ) (hi : i ≤ 4) : value σ (label (26+i)) = W.coeff i := by
  have he := h.w i
  rw [Ws,Series.slots,ite_eq_left hi] at he
  simpa [atom,Check.eval] using he

end Recorded

end J2.TwinQuint
