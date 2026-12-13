module

public import J2.Horizontal

/-!
# Existence of a heavy horizontal root

If every multiplicity is at most B, then f divides h^B. Differentiating
h^B = fR gives h R' = -R. This forces h to be linear, contradicting
deg f > B. No estimate of the number of distinct roots is needed.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f h R : Polynomial K} {B n : ℕ}

theorem dvd_pow_of_rootMultiplicity_le [IsAlgClosed K] (hf : f ≠ 0) (hh : h ≠ 0)
    (hd : f ∣ h^n) (hm : ∀ c : K, f.rootMultiplicity c ≤ B) :
    f ∣ h^B := by
  classical
  apply (IsAlgClosed.splits f).dvd_of_roots_le_roots hf
  rw [Multiset.le_iff_count]
  intro c
  rw [count_roots,count_roots]
  by_cases hr : f.IsRoot c
  · have he := hr.dvd hd
    rw [IsRoot.def,eval_pow] at he
    have hr' : h.IsRoot c := by
      rw [IsRoot.def]
      exact of_not_not fun hn => pow_ne_zero n hn he
    apply (hm c).trans
    rw [le_rootMultiplicity_iff (pow_ne_zero _ hh)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hr') B
  · rw [rootMultiplicity_eq_zero hr]
    exact Nat.zero_le _

theorem scaled_derivative_pow (h : Polynomial K) (B : ℕ) :
    h * derivative (h^B) = B * h^B * derivative h := by
  cases B with
  | zero => simp
  | succ B =>
    rw [derivative_pow,C_eq_natCast,Nat.succ_sub_one,pow_succ h B]
    ring

theorem derivative_quotient (hf : f ≠ 0) (he : h^B = f*R)
    (hode : h*derivative f - B*f*derivative h = f) :
    h * derivative R = -R := by
  have hder := scaled_derivative_pow h B
  rw [he,derivative_mul] at hder
  apply mul_left_cancel₀ hf
  calc
    _ = h * (derivative f * R + f * derivative R) - (h * derivative f) * R := by ring
    _ = -(h * derivative f - B*f*derivative h) * R := by rw [hder]; ring
    _ = _ := by rw [hode]; ring

variable [CharZero K]

theorem linear_of_negative_eigen (hh : h ≠ 0) (hr : R ≠ 0)
    (he : h * derivative R = -R) : h.natDegree = 1 := by
  have hn : derivative R ≠ 0 := fun hz => hr (by simpa [hz] using he.symm)
  have hpos := mt derivative_eq_zero.mpr hn
  have hd := congrArg natDegree he
  rw [natDegree_mul hh hn,natDegree_derivative,natDegree_neg] at hd
  omega

theorem heavy_root [IsAlgClosed K] (hf : f ≠ 0) (hdeg : B < f.natDegree)
    (hd : f ∣ h^n) (hode : h*derivative f - B*f*derivative h = f) :
    ∃ c : K, B < f.rootMultiplicity c := by
  have hh : h ≠ 0 := fun hz => hf (by simpa [hz] using hode.symm)
  by_contra! hm
  have he := dvd_pow_of_rootMultiplicity_le hf hh hd hm
  have hle := natDegree_le_of_dvd he (pow_ne_zero _ hh)
  obtain ⟨R,hR⟩ := he
  have hr : R ≠ 0 := right_ne_zero_of_mul (hR ▸ pow_ne_zero B hh : f*R ≠ 0)
  have heq := linear_of_negative_eigen hh hr (derivative_quotient hf hR hode)
  rw [natDegree_pow,heq,mul_one] at hle
  exact hdeg.not_ge hle

theorem heavy_row [IsAlgClosed K] {P : Plane K}
    (hp : P ≠ 0) (hw : MvPolynomial.IsWeightedHomogeneous (axis 1) P B)
    (ha : HasAux (axis 1) P) (hdeg : B < (row P).natDegree) :
    ∃ c : K, B < (row P).rootMultiplicity c := by
  obtain ⟨L,hl,hj,hd⟩ := ha.with_dvd hw hp (by simp [axis])
  have he : MvPolynomial.IsWeightedHomogeneous (axis 1) L 1 := by simpa [axis] using hl
  have hdiv := _root_.map_dvd (row (K := K)) hd
  rw [map_pow] at hdiv
  exact heavy_root (row_ne hw hp) hdeg hdiv (row_eigen hw he hj)

end J2
