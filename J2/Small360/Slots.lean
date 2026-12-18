module

public import J2.Small360.Basis

/-! # The local costs of the two rows at each parent -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Minors
variable {K : Type*} {s : Finset K} {z : K} {r q : Slot s s} {a v i j : ℕ}

def step (a v : ℕ) : Slot s s → ℕ :=
  Sum.elim (fun _ => 6*a+6*v) (fun _ => 8*a+9*v)

theorem sum_steps (s : Finset K) (a v : ℕ) :
    (∑ r : Slot s s, step a v r) = s.card*(14*a+15*v) := by
  rw [Fintype.sum_sum_type]
  simp only [step,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul]
  ring

theorem steps_le (r : Slot s s) : step a v r ≤ 8*a+9*v := by
  cases r <;> simp [step]
  omega

theorem at_mem (r : Slot s s) : centre r ∈ s := by
  cases r <;> exact Subtype.property _

theorem step_eq (hz : z ∈ s) (r : Slot s s) :
    6*a+6*v+(2*a+3*v)*depth z r =
      step a v r + (if z = centre r then 0 else 2*a+3*v) := by
  cases r with
  | inl i => by_cases h : z = i.val <;> simp [step,centre,depth,hz,h]
  | inr i =>
    by_cases h : z = i.val <;> simp [step,centre,depth,hz,h,i.property] <;> omega

theorem steps (ha : 0 < a) (hz : z ∈ s) (hi : 2*i ≤ step a v r+step a v q) :
    2*i ≤ cost a v (depth z r+depth z q) ∧
    ((2*i = cost a v (depth z r+depth z q) ∧ depth z r+depth z q ≠ 1) ↔
      2*i = step a v r+step a v q ∧ r = q ∧ z = centre r) := by
  have he : cost a v (depth z r+depth z q) =
      step a v r+(if z = centre r then 0 else 2*a+3*v) +
      (step a v q+(if z = centre q then 0 else 2*a+3*v)) := by
    rw [← step_eq hz r,← step_eq hz q,cost]
    ring
  rw [he]
  constructor
  · omega
  by_cases hr : z = centre r
  · by_cases hq : z = centre q
    · have hd : depth z r+depth z q ≠ 1 ↔ r = q := by
        cases r with
        | inl x =>
          cases q with
          | inl y =>
            have h : x = y := Subtype.ext (hr.symm.trans hq)
            subst y
            simp [depth,show z = x.val from hr]
          | inr y =>
            have h : x = y := Subtype.ext (hr.symm.trans hq)
            subst y
            simp [depth,show z = x.val from hr,x.property]
        | inr x =>
          cases q with
          | inr y =>
            have h : x = y := Subtype.ext (hr.symm.trans hq)
            subst y
            simp [depth,show z = x.val from hr,x.property]
          | inl y =>
            have h : x = y := Subtype.ext (hr.symm.trans hq)
            subst y
            simp [depth,show z = x.val from hr,x.property]
      rw [ite_eq_left hr,ite_eq_left hq,add_zero,add_zero,hd,and_iff_left hr]
    have hn : r ≠ q := fun he => hq (he ▸ hr)
    rw [ite_eq_right hq]
    exact ⟨fun hh => by omega,fun hh => (hn hh.2.1).elim⟩
  rw [ite_eq_right hr]
  exact ⟨fun hh => by omega,fun hh => (hr hh.2.2).elim⟩

end J2.Small360
