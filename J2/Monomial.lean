module

public import J2.Auxiliary
public import Mathlib.Tactic.LinearCombination

/-! # Monomial faces and the diagonal bracket -/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

def idx (i j : ℕ) : Exponent := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem idx_left (i j : ℕ) : idx i j 0 = i := by simp [idx]
@[simp] theorem idx_right (i j : ℕ) : idx i j 1 = j := by simp [idx]

theorem exp_ext {m n : Exponent} (h : m 0 = n 0) (k : m 1 = n 1) : m = n := by
  ext i
  fin_cases i
  · exact h
  · exact k

@[simp] theorem idx_eta (m : Exponent) : idx (m 0) (m 1) = m :=
  exp_ext (by simp) (by simp)

theorem wt_idx (w : Weight) (i j : ℕ) :
    wt w (idx i j) = i * w 0 + j * w 1 := by simp [wt_pair]

theorem wt_eq_of_mem {K : Type*} [CommRing K] {w : Weight} {P : Plane K}
    {a : ℤ} (h : IsWeightedHomogeneous w P a) {m : Exponent} (hm : m ∈ P.support) :
    wt w m = a := h (mem_support_iff.mp hm)

section
variable {K : Type*} [CommRing K] {P Q : Plane K} {w : Weight} {a : ℤ}
  {m : Exponent} {i j : ℕ}

theorem mem_face_iff : m ∈ (face w a P).support ↔ m ∈ P.support ∧ wt w m = a := by
  rw [face, support_weightedHomogeneousComponent]
  exact Finset.mem_filter

theorem top_of_mem (h : Bound w P a) (hm : m ∈ P.support) (he : wt w m = a) :
    Top w P a :=
  ⟨h, support_nonempty.mp ⟨m, mem_face_iff.mpr ⟨hm,he⟩⟩⟩

/-- A nonzero scalar times a prescribed monomial. -/
def MonoAt (P : Plane K) (i j : ℕ) : Prop :=
  ∃ c : K, c ≠ 0 ∧ P = C c * (x K ^ i * y K ^ j)

theorem monoAt_iff : MonoAt P i j ↔ P.support = {idx i j} := by
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩
    have he := monomial_pair (idx i j) c
    rw [idx_left, idx_right] at he
    rw [← he, support_monomial, ite_eq_right hc]
  · intro hs
    have hm : idx i j ∈ P.support := by rw [hs]; exact Finset.mem_singleton_self _
    refine ⟨_, mem_support_iff.mp hm, ?_⟩
    conv_lhs => rw [P.as_sum, hs, Finset.sum_singleton, monomial_pair, idx_left, idx_right]

theorem MonoAt.mem (h : MonoAt P i j) : idx i j ∈ P.support :=
  (monoAt_iff.mp h).symm ▸ Finset.mem_singleton_self _

theorem MonoAt.eq (h : MonoAt P i j) (hm : m ∈ P.support) : m = idx i j := by
  rwa [monoAt_iff.mp h, Finset.mem_singleton] at hm

theorem MonoAt.ne (h : MonoAt P i j) : P ≠ 0 := support_nonempty.mp ⟨_, h.mem⟩

theorem monoAt_of_unique (hp : P ≠ 0) (h : ∀ m ∈ P.support, m = idx i j) :
    MonoAt P i j := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  rw [monoAt_iff]
  ext n
  rw [Finset.mem_singleton]
  exact ⟨h n, fun e => (e.trans (h m hm).symm) ▸ hm⟩

theorem MonoAt.hom (h : MonoAt P i j) (w : Weight) :
    IsWeightedHomogeneous w P (wt w (idx i j)) := by
  intro m hm
  rw [h.eq (mem_support_iff.mpr hm)]
  rfl

theorem MonoAt.top (h : MonoAt P i j) (w : Weight) :
    Top w P (wt w (idx i j)) := top_of_homogeneous (h.hom w) h.ne

theorem MonoAt.swap (h : MonoAt P i j) : MonoAt (subst (y K) (x K) P) j i := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,hc,by simp [mul_comm]⟩

theorem MonoAt.C_mul [IsDomain K] (h : MonoAt P i j) {c : K} (hc : c ≠ 0) :
    MonoAt (C c * P) i j := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨c*d,mul_ne_zero hc hd,by rw [map_mul,mul_assoc]⟩

theorem MonoAt.pow [IsDomain K] (h : MonoAt P i j) (r : ℕ) :
    MonoAt (P^r) (r*i) (r*j) := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨d^r,pow_ne_zero _ hd,by rw [map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm i r, Nat.mul_comm j r]⟩

theorem coeff_euler_x (i : Fin 2) (P : Plane K) (m : Exponent) :
    (X i * pderiv i P).coeff m = (m i : K) * P.coeff m := by
  rw [coeff_X_mul', coeff_pderiv]
  split_ifs with h
  · have h' := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    rw [tsub_add_cancel_of_le h', Finsupp.tsub_apply, Finsupp.single_eq_same,
      ← Nat.cast_add_one, Nat.sub_add_cancel (Finsupp.single_le_iff.mp h'), mul_comm]
  · have he : m i = 0 := by
      exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)
    simp [he]

theorem coeff_jac_xy (P : Plane K) (m : Exponent) :
    (jac P (x K * y K)).coeff m =
      ((m 0 : K) - (m 1 : K)) * P.coeff m := by
  rw [jac_mul_right, jac_y, jac_swap (x K), jac_x, mul_neg, ← sub_eq_add_neg,
    coeff_sub, x, y, coeff_euler_x, coeff_euler_x, sub_mul]

end

section
variable {K : Type*} [Field K] [CharZero K] {P : Plane K} {w : Weight} {a : ℤ} {c : K}

omit [CharZero K] in
theorem xy_eigen_coeff (hj : jac P (C c * (x K * y K)) = P)
    {m : Exponent} (hm : m ∈ P.support) :
    c * ((m 0 : K) - m 1) = 1 := by
  have h := congrArg (fun p : Plane K => p.coeff m) hj
  rw [jac_C_mul_right, coeff_C_mul, coeff_jac_xy, ← mul_assoc] at h
  exact mul_right_cancel₀ (mem_support_iff.mp hm) (h.trans (one_mul _).symm)

theorem monoAt_of_xy (hp : P ≠ 0) (hP : IsWeightedHomogeneous w P a)
    (hw : w 0 + w 1 ≠ 0) (hj : jac P (C c * (x K * y K)) = P) :
    ∃ i j, MonoAt P i j ∧ i ≠ j := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  have he := xy_eigen_coeff hj hm
  have hc : c ≠ 0 := fun hz => by simp [hz] at he
  refine ⟨m 0,m 1,monoAt_of_unique hp ?_,fun hij => by simp [hij] at he⟩
  intro n hn
  rw [idx_eta]
  have hd := mul_left_cancel₀ hc (he.trans (xy_eigen_coeff hj hn).symm)
  have hd' : (m 0 : ℤ) - m 1 = n 0 - n 1 := by exact_mod_cast hd
  have h₁ := wt_eq_of_mem hP hm
  have h₂ := wt_eq_of_mem hP hn
  rw [wt_pair] at h₁ h₂
  have h₃ : (m 0 : ℤ) = n 0 := by
    apply mul_right_cancel₀ hw
    linear_combination h₁ - h₂ + (w 1) * hd'
  exact exp_ext (by omega) (by omega)

end
end J2
