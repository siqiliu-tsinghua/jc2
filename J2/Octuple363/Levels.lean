module

public import J2.Octuple363.Beam

/-! # Recovering a whole layer from its angular relations -/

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


abbrev Solve := ℕ → ℕ → Codes × Codes

def verifyCell (d : ℕ) (D : Data) (m t k : ℕ) (w : Codes × Codes) :=
  if Cell t k m then
    proves d (angular D m) (minus (term (D t k m)) [(marker t k m,lit 1)]) w.1 w.2
  else true

def checkCells (d : ℕ) (D : Data) (m t lo count : ℕ) (s : Solve) :=
  (List.range' lo count).all fun k => verifyCell d D m t k (s t k)

variable {d t k l : ℕ} {D : Data} {w : Codes × Codes} {s : Solve}

def LineFits (T : Charts K) (D : Data) (t m : ℕ) : Prop :=
  ∀ k, Fits T D t k m

theorem outside (h : Scheme T) (hm : m ≤ 6) (hc : ¬ Cell t k m) : Fits T D t k m := by
  rw [Fits,slot,ite_eq_right hc]
  exact not_ne_iff.mp (mt (h.sparse _ _ _ hm) hc)

variable [CharP K 59]

theorem verifyCell_ok (h : Scheme T) (hd : root (assign T) d = 0) (g : Known T D m)
    (hm : m+1 ≤ 6) (ht : t ≤ 1) (hv : verifyCell d D (m+1) t k w = true) :
    Fits T D t k (m+1) := by
  by_cases hc : Cell t k (m+1)
  · rw [verifyCell,ite_eq_left hc] at hv
    have he := sub_eq_zero.mp (proves_ok (angular_ok h hm g) hd
      (minus_ok (term_ok _ _) (atom _ _)) hv)
    rw [marker_ok _ ht (hc.small hm).2 (by omega) hm] at he
    rw [Fits,slot,ite_eq_left hc,← he]
    exact term_ok _ _
  exact outside h hm hc

theorem checkCells_ok (h : Scheme T) (hd : root (assign T) d = 0) (g : Known T D m)
    (hm : m+1 ≤ 6) (ht : t ≤ 1) (hc : checkCells d D (m+1) t l n s = true)
    (hl : l ≤ k) (hn : k < l+n) : Fits T D t k (m+1) :=
  verifyCell_ok h hd g hm ht (List.all_eq_true.mp hc _ (List.mem_range'_1.mpr ⟨hl,hn⟩))

omit [CharP K 59] in
theorem next_layer (h : Scheme T) (g : Known T D m) (hm : m+1 ≤ 6)
    (a : ∀ k < 10, Fits T D 0 k (m+1)) (b : ∀ k < 10, Fits T D 1 k (m+1)) :
    Known T D (m+1) := by
  intro t ht k j hj
  rcases hj.eq_or_lt with rfl|hl
  · by_cases hk : k < 10
    · interval_cases t
      · exact a _ hk
      exact b _ hk
    exact outside h hm (fun hc => hk (Nat.lt_succ_of_le (hc.small hm).2))
  exact g _ ht _ _ (by omega)

end Verify

end J2.Octuple363
