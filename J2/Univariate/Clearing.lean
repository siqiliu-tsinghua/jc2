module

public import J2.Univariate.Relation

/-! # Clearing the local clock equation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g h j N D : Polynomial K} {m n : ℕ} {c : K}

theorem log_step (he : f ∣ N*derivative f) (hg : f ∣ N^n*g) :
    f ∣ N^(n+1)*derivative g := by
  have h₁ : f ∣ N*derivative (N^n*g) := by
    obtain ⟨r,hr⟩ := hg
    rw [hr,derivative_mul,mul_add,← mul_assoc,mul_left_comm N f]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_right f _)
  have h₂ : N*derivative (N^n*g) =
      N^n*g*(n*derivative N) + N^(n+1)*derivative g := by
    rw [derivative_mul,mul_add,← mul_assoc,scaled_derivative_pow,pow_succ]
    ring
  rw [h₂] at h₁
  exact (dvd_add_right (dvd_mul_of_dvd_left hg _)).mp h₁

variable [CharZero K]

theorem log_power (he : f ∣ N*derivative f) (hg : g ≠ 0) (hh : f ∣ N^n*g) :
    f ∣ N^(n+g.natDegree) := by
  induction hk : g.natDegree using Nat.strong_induction_on generalizing n g with
  | h k ih =>
    by_cases hz : g.natDegree = 0
    · have heq := eq_C_of_natDegree_eq_zero hz
      have hc : g.coeff 0 ≠ 0 := fun h₀ => hg (by rw [heq,h₀,map_zero])
      have hu : IsUnit g := by rw [heq]; exact (isUnit_iff_ne_zero.mpr hc).map _
      exact (hu.dvd_mul_right.mp hh).trans (pow_dvd_pow _ (by omega))
    · have hd : (derivative g).natDegree < k := (natDegree_derivative_lt hz).trans_eq hk
      exact (ih _ hd (mt derivative_eq_zero.mp hz) (log_step he hh) rfl).trans
        (pow_dvd_pow _ (by omega))

theorem log_unit (hf : f ≠ 0) (hd : D ≠ 0) (hr : IsRelPrime N D)
    (hn : 0 < n)
    (he : f*D ∣ N*((n:Polynomial K)*f*derivative D + m*D*derivative f)) :
    IsUnit D := by
  have hlog : f^m * D^n ∣ N*derivative (f^m * D^n) := by
    obtain ⟨R,hR⟩ := he
    refine ⟨R,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero hf hd)
    calc
      _ = N*(D*(f*derivative (f^m))*D^n + f*f^m*(D*derivative (D^n))) := by
        rw [derivative_mul]; ring
      _ = (f^m*D^n)*(N*((n:Polynomial K)*f*derivative D + m*D*derivative f)) := by
        rw [scaled_derivative_pow,scaled_derivative_pow]; ring
      _ = _ := by rw [hR]; ring
  have hpow := log_power hlog (mul_ne_zero (pow_ne_zero m hf) (pow_ne_zero n hd))
    (n := 0) (by simp)
  exact hr.symm.pow_right.isUnit_of_dvd
    ((dvd_mul_of_dvd_right (dvd_pow_self D hn.ne') (f^m)).trans hpow)

def FractionClock (m n : ℕ) (f N D : Polynomial K) (c : K) : Prop :=
  n*f*(derivative N*D-N*derivative D) - m*derivative f*N*D = C c*f*D^2

omit [CharZero K] in
theorem FractionClock.reduce (he : FractionClock m n f (h*N) (h*D) c) (hh : h ≠ 0) :
    FractionClock m n f N D c := by
  unfold FractionClock at *
  rw [derivative_mul,derivative_mul] at he
  apply mul_left_cancel₀ (mul_ne_zero hh hh)
  linear_combination he

theorem FractionClock.clear (he : FractionClock m n f N D c) (hn : 0 < n)
    (hf : f ≠ 0) (hd : D ≠ 0) (hnz : N ≠ 0) : D ∣ N := by
  obtain ⟨V,W,U,hr,rfl,rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors N hnz D
  have h₁ := he.reduce (left_ne_zero_of_mul hd)
  have hu : IsUnit W := by
    apply log_unit (m := m) hf (right_ne_zero_of_mul hd) hr hn
    refine ⟨(n:Polynomial K)*derivative V-C c*W,?_⟩
    unfold FractionClock at h₁
    linear_combination -h₁
  exact mul_dvd_mul_left _ hu.dvd

omit [CharZero K] in
theorem FractionClock.solution (he : FractionClock m n f (D*h) D c) (hm : 0 < m)
    (hn : 0 < n) (hf : f ≠ 0) (hd : D ≠ 0) (hc : c ≠ 0) : Clock m n f h (-c) := by
  refine ⟨hm,hn,hf,neg_ne_zero.mpr hc,?_⟩
  unfold FractionClock at he
  rw [derivative_mul] at he
  rw [map_neg]
  apply mul_left_cancel₀ (mul_ne_zero hd hd)
  linear_combination -he

variable {A B E : ℤ}

theorem clock_of_stop (hf : f ≠ 0) (hg : g ≠ 0) (hj : j ≠ 0)
    (ha : 0 < A) (he : 0 < E) (hc : c ≠ 0)
    (hr : RowRel A (A+B-E) f j)
    (hstop : (A:Polynomial K)*f*derivative g - (B:Polynomial K)*g*derivative f = C c*j) :
    ∃ S : Polynomial K, f*g = j*S ∧ Clock E.toNat A.toNat f S (-c) := by
  have hfrac : FractionClock E.toNat A.toNat f (f*g) j c := by
    unfold FractionClock
    rw [show (A.toNat:Polynomial K) = (A:Polynomial K) by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.le],
        show (E.toNat:Polynomial K) = (E:Polynomial K) by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg he.le],derivative_mul]
    unfold RowRel at hr
    rw [Int.cast_sub,Int.cast_add] at hr
    linear_combination f*j*hstop - f*g*hr
  obtain ⟨S,hS⟩ := hfrac.clear (by omega) hf hj (mul_ne_zero hf hg)
  rw [hS] at hfrac
  exact ⟨S,hS,hfrac.solution (by omega) (by omega) hf hj hc⟩

end J2
