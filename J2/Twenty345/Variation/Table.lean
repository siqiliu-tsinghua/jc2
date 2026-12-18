module

public import J2.Twenty345.Variation.Conditions
public import J2.Check.Remainder
public import J2.Check.Projective

/-! # Checking the quintic division and the six coefficient constraints -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open Check TwoFiftyFive
variable {K : Type*} [Field K] [CharP K 7] {F : K[X]} {σ : ℕ → K}

def quintic := Triple.block [] 0 5 false

def vals (F : K[X]) (i : ℕ) := F.coeff (decode i)

omit [CharP K 7] in
theorem Conditions.model (h : Conditions F) : ModelsCoeffs (vals F) quintic F := by
  apply Triple.models_block h.monic h.degree (by simp) _ (start _) rfl
  intro i hi
  exact (value_label (fun j => F.coeff j) (by omega : 0+i < 512)).trans (by simp)

structure Data where
  q : List Check.Sum
  r : List Check.Sum
  probes : List (ℕ × Check.Sum)
  traces : List (ℕ × Check.Sum)

namespace Data
variable {w : Data}

def division (w : Data) := Series.division 7 5 17 quintic (Series.var.pow 17) w.q w.r

def trace (w : Data) (j : ℕ) :=
  ((quintic.deriv.prod (Series.var.pow j)).prod (Series.table w.q)) 16

def probe (w : Data) (j : ℕ) :=
  let q := Series.table w.q
  let p := Series.var.pow j
  let a := ((q.deriv.scalar 2).prod p).plus ((q.scalar 3).prod p.deriv)
  ((Series.var.prod a).prod q) 16

def rows (w : Data) := w.probes.map Prod.snd ++ w.traces.map Prod.snd

structure Valid (w : Data) : Prop where
  div : w.division = true
  tests : (w.probes.all fun r => r.1 ≤ 2 && modZero 7 (minus r.2 (w.probe r.1))) = true
  sums : (w.traces.all fun r => (r.1 == 2 || r.1 == 11 || r.1 == 12) &&
    modZero 7 (minus r.2 (w.trace r.1))) = true

theorem Valid.quot (v : Valid w) (h : Conditions F) :
    ModelsCoeffs (vals F) (Series.table w.q) (X^17 /ₘ F) := by
  have hd := v.div
  rw [division,Series.division,Bool.and_eq_true,decide_eq_true_eq] at hd
  let σ := vals F
  have he := ((ModelsCoeffs.var σ).pow 17).diff
    ((h.model.prod (ModelsCoeffs.table σ w.q)).plus (ModelsCoeffs.table σ w.r))
  have hz := he.equation ((natDegree_sub_le ..).trans (max_le_max
    (natDegree_X_pow _).le ((natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add h.degree.le (realize_le σ w.q)))
      ((realize_le σ w.r).trans (hd.1.trans (Nat.le_add_right ..))))))) hd.2
  have hr : (realize σ w.r).degree < F.degree :=
    degree_lt_degree ((realize_lt σ (by decide : 0 < 5) hd.1).trans_eq h.degree.symm)
  rw [(div_modByMonic_unique _ _ h.monic ⟨(add_comm ..).trans (sub_eq_zero.mp hz).symm,hr⟩).1]
  exact ModelsCoeffs.table (vals F) w.q

theorem Valid.zero (v : Valid w) (h : Conditions F) : Zeroes (vals F) w.rows := by
  have hq := v.quot h
  have hx := ModelsCoeffs.var (vals F)
  intro p hp
  rw [rows,List.mem_append] at hp
  rcases hp with hp|hp
  · obtain ⟨⟨j,p⟩,hj,rfl⟩ := List.mem_map.mp hp
    have hh := List.all_eq_true.mp v.tests _ hj
    change (decide (j ≤ 2) && modZero 7 (minus p (w.probe j))) = true at hh
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    have he : Check.eval (vals F) (w.probe j) =
        (X*act (X^17 /ₘ F) (X^j)*(X^17 /ₘ F)).coeff 16 := by
      have hl := hx.pow j
      simpa only [probe,act,Int.cast_ofNat,map_ofNat] using
        ((hx.prod (((hq.deriv.scalar 2).prod hl).plus ((hq.scalar 3).prod hl.deriv))).prod hq) 16
    have hz := eval_modZero (σ := vals F) hh.2
    rwa [eval_minus,he,h.test _ hh.1,sub_zero] at hz
  · obtain ⟨⟨j,p⟩,hj,rfl⟩ := List.mem_map.mp hp
    have hh := List.all_eq_true.mp v.sums _ hj
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
    have he := ((h.model.deriv.prod (hx.pow j)).prod hq) 16
    have hz := eval_modZero (σ := vals F) hh.2
    rwa [eval_minus,trace,he,h.trace _ (by tauto),sub_zero] at hz

theorem Valid.impossible (v : Valid w) (h : Conditions F) (g : Groups)
    (he : modChunk 7 w.rows g (Triple.saturate (atom 0) [(1,1)] 4) = true) : False := by
  have hz := (v.zero h).chunk he
  have hv : Check.eval (vals F) (atom 0) ≠ 0 :=
    (eval_atom (fun i => F.coeff i) (by decide : 0 < 512)).trans_ne h.unit
  simp only [Triple.saturate,Check.eval_mul,mul_eq_zero,hv,false_or] at hz
  simp [Check.eval,value_one] at hz

end Data

end J2.Twenty345.Variation
