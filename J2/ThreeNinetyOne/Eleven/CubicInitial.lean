module

public import J2.ThreeNinetyOne.Eleven.CubicWeights
public import J2.ThreeNinetyOne.Eleven.BinaryWeights
public import J2.Good.Initial

/-! # Reducing the two weighted leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


structure Basis (O : ValuationSubring K) (t p q : K) (E P Q : ResidueField O) : Prop where
  nz : t ≠ 0
  small : Red O t 0
  seven : Red O (t⁻¹^21*7) E
  left : Red O (t⁻¹^2*p) P
  right : Red O (t⁻¹^3*q) Q
  active : E ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0

theorem order7_dvd (n : ℕ) : 7^(order7 n) ∣ n := by
  unfold order7
  split_ifs with h h'
  · exact h
  · exact h'
  exact one_dvd _

variable [CharP (ResidueField O) 7]

theorem Basis.monomial (x : Basis O t p q E P Q) (c : ℕ × ℕ → ℕ)
    (a : ℕ × ℕ) (ha : n ≤ weight7 c a) :
    Red O (t⁻¹^n*((c a:K)*p^a.1*q^a.2))
      ((leadingRow c n a:ResidueField O)*E^order7 (c a)*P^a.1*Q^a.2) := by
  have hw : Red O (t⁻¹^n*t^weight7 c a*((c a/7^order7 (c a):ℕ):K))
      (leadingRow c n a:ResidueField O) := by
    rw [inv_pow,mul_comm (t^n)⁻¹,← pow_sub₀ _ x.nz ha,leadingRow]
    by_cases he : weight7 c a = n
    · rw [ite_eq_left he,Nat.sub_eq_zero_of_le he.le,pow_zero,one_mul]
      exact red_mod O _
    rw [ite_eq_right he,Nat.cast_zero]
    have h := (x.small.pow (weight7 c a-n)).mul (red_mod O (c a/7^order7 (c a)))
    rwa [zero_pow (by omega : weight7 c a-n ≠ 0),zero_mul] at h
  have hd : (((c a/7^order7 (c a):ℕ):K))*(7:K)^order7 (c a) = (c a:K) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → K)
      (Nat.div_mul_cancel (order7_dvd (c a)))
  have h := ((hw.mul (x.seven.pow (order7 (c a)))).mul (x.left.pow a.1)).mul
    (x.right.pow a.2)
  rw [← hd]
  convert h using 1
  unfold weight7 size
  have ht := x.nz
  rw [pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  simp only [mul_pow,inv_pow]
  field_simp

def initialRow (E P Q : ResidueField O) (c : ℕ × ℕ → ℕ) (n : ℕ) :=
  ∑ a ∈ triangle 48, (leadingRow c n a:ResidueField O)*E^order7 (c a)*P^a.1*Q^a.2

theorem Basis.expand_initial (x : Basis O t p q E P Q) (c : ℕ × ℕ → ℕ)
    (ha : ∀ a ∈ triangle 48, n ≤ weight7 c a) :
    Red O (t⁻¹^n*expand p q c) (initialRow E P Q c n) := by
  rw [expand,Finset.mul_sum]
  exact red_sum fun a h => x.monomial c a (ha a h)

omit [CharP (ResidueField O) 7] in
theorem first_slots (E P Q : ResidueField O) :
    initialRow E P Q row23 23 = 3*E*P+4*P*Q^7+P^7*Q^3+2*P^10*Q := by
  let U : Finset (ℕ × ℕ) := {(1,0),(1,7),(7,3),(10,1)}
  have hu : U ⊆ triangle 48 := by
    intro a ha
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [mem_triangle] <;> decide
  rw [initialRow,← Finset.sum_subset hu (by
    intro a ha hn
    simp only [U,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp only [(slots23 a ha).2,early23,ite_eq_right hn.1,ite_eq_right hn.2.1,ite_eq_right hn.2.2.1,
      ite_eq_right hn.2.2.2,Nat.cast_zero,zero_mul])]
  have hl : ∀ a ∈ U, leadingRow row23 23 a = early23 a := fun a ha => (slots23 a (hu ha)).2
  unfold U
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [hl _ (by simp [U] : (1,0) ∈ U),hl _ (by simp [U] : (1,7) ∈ U),
    hl _ (by simp [U] : (7,3) ∈ U),hl _ (by simp [U] : (10,1) ∈ U),early23,
    show order7 (row23 (1,0)) = 1 by decide +kernel,
    show order7 (row23 (1,7)) = 0 by decide +kernel,
    show order7 (row23 (7,3)) = 0 by decide +kernel,
    show order7 (row23 (10,1)) = 0 by decide +kernel]
  ring

omit [CharP (ResidueField O) 7] in
theorem second_slots (E P Q : ResidueField O) :
    initialRow E P Q row24 24 = 3*E*Q+4*Q^8+3*P^9*Q^2+5*P^12 := by
  let U : Finset (ℕ × ℕ) := {(0,1),(0,8),(9,2),(12,0)}
  have hu : U ⊆ triangle 48 := by
    intro a ha
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [mem_triangle] <;> decide
  rw [initialRow,← Finset.sum_subset hu (by
    intro a ha hn
    simp only [U,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp only [(slots24 a ha).2,early24,ite_eq_right hn.1,ite_eq_right hn.2.1,ite_eq_right hn.2.2.1,
      ite_eq_right hn.2.2.2,Nat.cast_zero,zero_mul])]
  have hl : ∀ a ∈ U, leadingRow row24 24 a = early24 a := fun a ha => (slots24 a (hu ha)).2
  unfold U
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [hl _ (by simp [U] : (0,1) ∈ U),hl _ (by simp [U] : (0,8) ∈ U),
    hl _ (by simp [U] : (9,2) ∈ U),hl _ (by simp [U] : (12,0) ∈ U),early24,
    show order7 (row24 (0,1)) = 1 by decide +kernel,
    show order7 (row24 (0,8)) = 0 by decide +kernel,
    show order7 (row24 (9,2)) = 0 by decide +kernel,
    show order7 (row24 (12,0)) = 0 by decide +kernel]
  ring

theorem Basis.first (x : Basis O t p q E P Q) :
    Red O (t⁻¹^23*(cubic p q^481).coeff 47) (3*E*P+4*P*Q^7+P^7*Q^3+2*P^10*Q) := by
  rw [← first_slots,← expand_window _ _ (by decide : 47 ≤ 48)]
  exact x.expand_initial row23 fun a ha => (slots23 a ha).1

theorem Basis.second (x : Basis O t p q E P Q) :
    Red O (t⁻¹^24*((cubic p q^481).coeff 47+(cubic p q^481).coeff 48))
      (3*E*Q+4*Q^8+3*P^9*Q^2+5*P^12) := by
  rw [← second_slots,← expand_both]
  exact x.expand_initial row24 fun a ha => (slots24 a ha).1

end DoublePlus

end J2.ThreeNinetyOne.Eleven
