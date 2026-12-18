module

public import J2.Seven360.Cert.Top

/-! # Identifying quotients and remainders modulo the normalized cubic -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

open Series Cell

/-- The three scalar entries give the coefficients of the remainder. -/
def reduction (s : Series) (qs rs : List ℕ) :=
  testEq s (plus (readAll rs) (times main (readAll qs)))

def clock : Series := minus (times (derive main) (raise other 5)) one
def constantRows : List ℕ := [r0.a,r4.a,r9.a]

theorem clock_check : reduction clock tAux constantRows = true := by decide +kernel
theorem quotient_check : reduction (raise other 5) tQuot tRest = true := by decide +kernel

variable {K : Type*} [Field K] {x t z y : K} {s : Series} {f : K[X]} {qs rs : List ℕ}

theorem cubic_data (x t z : K) :
    (cubic x t z).Monic ∧ (cubic x t z).natDegree = 3 := by
  have hd : (cubic x t z).natDegree ≤ 3 := by unfold cubic; compute_degree
  have hc : (cubic x t z).coeff 3 = 1 := by
    simp [cubic,coeff_add,coeff_X_pow]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc.trans_ne one_ne_zero)⟩

theorem short_degree (x t z y : K) (hrs : rs.length ≤ 3) :
    (value x t z y rs).degree < (cubic x t z).degree := by
  obtain ⟨hm,hd⟩ := cubic_data x t z
  rw [degree_eq_natDegree hm.ne_zero,hd]
  suffices h : ∀ i ≥ rs.length, (value x t z y rs).coeff i = 0 from
    (degree_lt_iff_coeff_zero _ 3).mpr (fun i hi => h i (hrs.trans hi))
  clear hrs
  induction rs with
  | nil => simp [value]
  | cons i rs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      rw [value,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul,ih _ (by omega)]

variable [CharP K 17]

theorem reduce (h : Holds x t z y s f) (hrs : rs.length ≤ 3)
    (hc : reduction s qs rs = true) :
    f /ₘ cubic x t z = value x t z y qs ∧ f %ₘ cubic x t z = value x t z y rs := by
  refine div_modByMonic_unique _ _ (cubic_data x t z).1 ⟨?_,short_degree _ _ _ _ hrs⟩
  exact (h.eq ((value_ok x t z y rs).add ((main_ok x t z y).mult (value_ok x t z y qs))) hc).symm

theorem clock_ok (x t z y : K) :
    Holds x t z y clock (derivative (cubic x t z)*square y^5-1) :=
  ((main_ok x t z y).deriv.mult ((other_ok x t z y).power 5)).sub (one_ok x t z y)

theorem auxiliary_ok (x t z y : K) :
    Holds x t z y (readAll tAux) (auxiliary (cubic x t z) (square y)) := by
  rw [auxiliary,(reduce (clock_ok x t z y) (by decide : constantRows.length ≤ 3) clock_check).1]
  exact value_ok x t z y tAux

theorem quotient_ok (x t z y : K) :
    Holds x t z y (readAll tQuot) (square y^5 /ₘ cubic x t z) := by
  rw [(reduce ((other_ok x t z y).power 5) (by decide : tRest.length ≤ 3) quotient_check).1]
  exact value_ok x t z y tQuot

end J2.Seven360.Cert
