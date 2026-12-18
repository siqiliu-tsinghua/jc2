module

public import J2.Octuple363.TopFlat
public import J2.Octuple363.TopModulus
public import J2.Octuple363.TopThird
public import J2.Octuple363.TopFourth
public import J2.Octuple363.TopFifth
public import J2.Octuple363.Companion

/-! # Determining the coordinates from one angular parameter -/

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


variable [CharP K 59]

theorem separator (h : Scheme T) (ht : Active true T) : T 0 1 0 ≠ 0 := by
  intro ha
  have hz := obtain_zero (flat_equations h ha) (atom _ (7^6)) (cs := certFlat) rfl verifyFlat
  rw [Check.value_pow,value_prime _ (by decide : Nat.Prime 7)] at hz
  exact h.top ht (eq_zero_of_pow_eq_zero hz)

theorem relation (h : Scheme T) (ha : T 0 1 0 = 1) : root (assign T) modulus = 0 :=
  obtain_zero (unit_equations h ha) (term_const _ modulus) (cs := certModulus) rfl verifyModulus

theorem shape (h : Scheme T) (ha : T 0 1 0 = 1) (i : ℕ) :
    Holds (assign T) (term (baseF i)) (T 0 i 0) := by
  have he := unit_equations h ha
  have h3 := obtain_zero he (minus_ok (term_const _ a3) (atom _ 3))
    (cs := certThird) rfl verifyThird
  rw [sub_eq_zero,value_prime _ (by decide : Nat.Prime 3)] at h3
  change root (assign T) a3 = T 0 3 0 at h3
  have h4 := obtain_zero he (minus_ok (term_const _ a4) (atom _ 5))
    (cs := certFourth) rfl verifyFourth
  rw [sub_eq_zero,value_prime _ (by decide : Nat.Prime 5)] at h4
  change root (assign T) a4 = T 0 4 0 at h4
  have h5 := obtain_zero he (minus_ok (term_const _ a5) (atom _ 7))
    (cs := certFifth) rfl verifyFifth
  rw [sub_eq_zero,value_prime _ (by decide : Nat.Prime 7)] at h5
  change root (assign T) a5 = T 0 5 0 at h5
  rcases lt_or_ge i 6 with hi|hi
  · interval_cases i
    · rw [h.first,← root_one (assign T)]; exact term_const (assign T) a0
    · rw [ha,← root_one (assign T)]; exact term_const (assign T) a1
    · have h₂ : root (assign T) a2 = T 0 2 0 := by
        have hh : root (assign T) a2 = value (assign T) 2 := by
          rfl
        rw [hh,value_prime _ (by decide : Nat.Prime 2)]; rfl
      rw [← h₂]; exact term_const _ _
    · rw [← h3]; exact term_const _ _
    · rw [← h4]; exact term_const _ _
    rw [← h5]; exact term_const _ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.left _ (by omega)

theorem companion_shape (h : Scheme T) (ha : T 0 1 0 = 1) (i : ℕ) :
    Holds (assign T) (term (baseG i)) (T 1 i 0) := by
  rcases le_or_gt i 8 with hi|hi
  · rw [get_angles h (shape h ha) rfl (relation h ha) companion_test _ hi]
    exact term_ok _ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.right _ (by omega)

end Verify

end J2.Octuple363
