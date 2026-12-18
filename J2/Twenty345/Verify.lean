module

public import J2.Twenty345.Tile

/-! # Verification of the remainder and its weighted elimination over characteristic five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Check

structure Certificate where
  m : Layout
  steps : List Step
  source : Check.Sum
  clockRows : List (ℕ × Check.Sum)
  quotient : List Check.Sum
  rest : List Check.Sum

namespace Certificate

def polys (w : Certificate) :=
  w.clockRows.map Prod.snd ++ w.rest.drop 1

def clock (w : Certificate) :=
  let p := w.m.rows (facts w.steps)
  modZero 5 (minus w.source (p 0)) && w.clockRows.all (fun a =>
    0 < a.1 && modZero 5 (minus a.2 (p a.1)))

def remainder (w : Certificate) :=
  let db := facts w.steps
  Series.division 5 w.m.n (w.m.k*7+w.m.d*4+w.m.l)
    (block db 0 w.m.n (w.m.n != 5)) (w.m.product db) w.quotient w.rest

structure Valid (w : Certificate) : Prop where
  small : w.m.small = true
  triangular : w.m.triangular w.steps = true
  rows : w.clock = true
  div : w.remainder = true

end Certificate

variable {F : Type*} [Field F] {T D L E : Polynomial F} {u : F}
    {w : Certificate} {σ : ℕ → F}

structure Constraints (σ : ℕ → F) (w : Certificate) : Prop where
  source : Check.eval σ w.source ≠ 0
  eqs : Zeroes σ w.polys

theorem Tile.rest {n d l k : ℕ} (h : Tile n d l k T D L E u)
    (hn : 0 < n) {R : Polynomial F} (hd : T ∣ E^7*D^4*L-R) (hr : R.natDegree < n)
    (i : ℕ) (hi : 0 < i) : R.coeff i = 0 := by
  obtain ⟨c,hc⟩ := h.phase
  have dv := dvd_sub hc hd
  rw [sub_sub_sub_cancel_left] at dv
  have he : R-C c = 0 := by
    by_contra hv
    have ht := natDegree_le_of_dvd dv hv
    rw [h.dt] at ht
    exact not_lt_of_ge ht ((natDegree_sub_le ..).trans_lt
      (max_lt hr (by rw [natDegree_C]; exact hn)))
  rw [sub_eq_zero.mp he,coeff_C,ite_eq_right hi.ne']

variable [CharP F 5]

theorem Certificate.Valid.derive (v : w.Valid)
    (h : Tile w.m.n w.m.d w.m.l w.m.k T D L E u) :
    Constraints (env T D L E 0) w := by
  let σ := env T D L E 0
  obtain ⟨hb,hu⟩ := h.steps v.small v.triangular
  have b := h.view v.small hb hu
  have hw := b.clock
  have hc := v.rows
  rw [Certificate.clock,Bool.and_eq_true] at hc
  have hn : 0 < w.m.n := by
    have he := v.small
    simp only [Layout.small,Bool.and_eq_true,decide_eq_true_eq] at he
    exact he.1.1.1.1
  refine ⟨?_,Zeroes.append ?_ ?_⟩
  · have he := eval_modZero (σ := σ) hc.1
    rw [eval_minus,hw 0,h.clock,coeff_C,ite_eq_left rfl,sub_eq_zero] at he
    exact he ▸ h.source
  · intro q hq
    obtain ⟨⟨i,q⟩,hi,rfl⟩ := List.mem_map.mp hq
    have he := List.all_eq_true.mp hc.2 _ hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    have hz := eval_modZero (σ := σ) he.2
    rw [eval_minus,hw i,h.clock,coeff_C,ite_eq_right he.1.ne',sub_zero] at hz
    exact hz
  have hm := ((b.e.pow 7).prod (b.d.pow 4)).prod b.l
  have hd : (E^7*D^4*L).natDegree ≤ w.m.k*7+w.m.d*4+w.m.l := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add _ h.dl.le
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow,h.de,h.dd,mul_comm 7,mul_comm 4]
  obtain ⟨ha,la⟩ := b.t.division hm h.dt.le hd v.div
  intro q hq
  obtain ⟨i,hi,hq⟩ := List.getElem_of_mem hq
  rw [List.getElem_drop] at hq
  have hh := h.rest hn ha (realize_lt σ hn la) (1+i) (by omega)
  rw [← ModelsCoeffs.table,Series.table,List.getElem?_eq_getElem (by rw [List.length_drop] at hi; omega),hq] at hh
  exact hh

theorem Constraints.consequence (h : Constraints σ w) (f : Check.Sum) (k : ℕ)
    (gs : Groups) (he : modChunk 5 w.polys gs (saturate w.source f k) = true) :
    Check.eval σ f = 0 := by
  have hz := h.eqs.chunk he
  clear he
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [saturate,Check.eval_mul] at hz
    exact ih ((mul_eq_zero.mp hz).resolve_left h.source)

theorem Constraints.impossible (h : Constraints σ w) (k : ℕ)
    (gs : Groups) (he : modChunk 5 w.polys gs (saturate w.source [(1,1)] k) = true) :
    False := by
  simpa [Check.eval,value_one] using h.consequence [(1,1)] k gs he

end J2.Twenty345
