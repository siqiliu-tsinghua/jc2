module

public import J2.Octuple363.Products

/-! # Triangular recovery of powers and quotients over the angular parameter -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


variable [CharP K 59] {t k d : ℕ} {D : Data}

theorem slot_product (h : Scheme T) (hd : root (assign T) d = 0)
    (ht : 2 ≤ t) (hu : t ≤ 10) (hv : Verified d D t)
    (hs : ∀ r < t, ChartFits T D r) : ChartFits T D t := by
  intro k m hm
  by_cases hc : Cell t k m
  · have hl : Cut 4 k m := by
      simpa [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,hu] using hc
    have hr : (pair t).1 < t ∧ (pair t).2 < t := by interval_cases t <;> decide
    obtain ⟨q,hq⟩ := hv _ _ hm hc
    rw [productTest,ite_eq_left hu,slot,ite_eq_left hc] at hq
    have he := slotProduct_ok (k := k) (skip := false) (hs _ hr.1) hm
      (b := (pair t).2) (fun i j _ hh => hs _ hr.2 i j hh)
    have hx := sub_eq_zero.mp (verified hd (minus_ok (term_ok _ _) he) hq)
    rw [rest_all,← h.link _ ht hu _ _ hl] at hx
    rw [Fits,slot,ite_eq_left hc,← hx]
    exact term_ok _ _
  exact outside h hm hc

theorem slot_ratio (h : Scheme T) (hd : root (assign T) d = 0)
    (ht : 11 ≤ t) (hu : t ≤ 14) (hv : Verified d D t)
    (hs : ∀ r < t, ChartFits T D r) : ChartFits T D t := by
  intro k m
  induction eq : k+m using Nat.strong_induction_on generalizing k m with
  | h a ih =>
    intro hm
    by_cases hc : Cell t k m
    · have hl : Cut (t-10) k m := by
        simpa [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,
          show ¬ t ≤ 10 by omega,hu] using hc
      obtain ⟨q,hq⟩ := hv _ _ hm hc
      rw [productTest,ite_eq_right (by omega)] at hq
      conv at hq =>
        lhs; arg 2; lhs; rhs; rw [slot,ite_eq_left hc]
      have he := slotProduct_ok (k := k) (skip := true) (hs (t-8) (by omega)) hm
        (b := t) (fun i j hi hj => ih _ (by specialize hi rfl; omega) i j rfl hj)
      have hx := sub_eq_zero.mp (verified hd (minus_ok
        (he.merge (term_ok _ _)) (hs (t-4) (by omega) k m hm)) hq)
      have hw := h.divide (t-10) (by omega) (by omega) k m hl
      rw [show 6+(t-10) = t-4 by omega,show 2+(t-10) = t-8 by omega,
        show 10+(t-10) = t by omega,← rest_skip _ _ _ _ _ (h.origin (by omega))] at hw
      rw [Fits,slot,ite_eq_left hc,← add_left_cancel (hx.trans hw)]
      exact term_ok _ _
    exact outside h hm hc

theorem expand_all (h : Scheme T) (hd : root (assign T) d = 0) (hg : Known T D 6)
    (hv : ∀ t, 2 ≤ t → t ≤ 14 → Verified d D t) : Products T D 14 := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge t 2 with hl|hl
    · exact hg t (by omega)
    rcases le_or_gt t 10 with hu|hu
    · exact slot_product h hd hl hu (hv _ hl ht) (fun i hi => ih i hi (by omega))
    exact slot_ratio h hd hu ht (hv _ hl ht) (fun i hi => ih i hi (by omega))

end Verify

end J2.Octuple363
