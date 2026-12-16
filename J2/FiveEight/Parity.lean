module

public import J2.FiveEight.Axis
public import J2.Poles.SquareLaw
public import Mathlib.Algebra.Polynomial.Reverse

/-! # Arithmetic of the first odd coefficient of a reversed polynomial -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

/-- The first possible odd coefficient has index d. -/
def EvenBelow (A : K[X]) (d : ℕ) : Prop :=
  ∀ i < d, i % 2 = 1 → A.coeff i = 0

theorem pow_base (A : K[X]) (p : ℕ) : (A^p).coeff 0 = (A.coeff 0)^p := by
  rw [coeff_zero_eq_eval_zero,eval_pow,coeff_zero_eq_eval_zero]

namespace EvenBelow

theorem lower (h : EvenBelow A d) (hj : j ≤ d) : EvenBelow A j :=
  fun i hi => h i (hi.trans_le hj)

theorem product (h : EvenBelow A d) (g : EvenBelow B d) (hd : d % 2 = 1) :
    (A*B).coeff d = A.coeff d*B.coeff 0 + A.coeff 0*B.coeff d := by
  rw [coeff_product,Finset.sum_range_succ,tsub_self,add_comm]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hn
    have hi' := Finset.mem_range.mp hi
    rcases (show i%2 = 1 ∨ (d-i)%2 = 1 by omega) with he|he
    · rw [h i hi' he,zero_mul]
    rw [g _ (by omega) he,mul_zero]
  intro he
  exact (he (Finset.mem_range.mpr (by omega))).elim

theorem mul (h : EvenBelow A d) (g : EvenBelow B d) : EvenBelow (A*B) d := by
  intro i hi ho
  rw [(h.lower hi.le).product (g.lower hi.le) ho,h i hi ho,g i hi ho,
    zero_mul,mul_zero,add_zero]

theorem pow (h : EvenBelow A d) (p : ℕ) : EvenBelow (A^p) d := by
  induction p with
  | zero => intro i _ ho; simp [coeff_one,show i ≠ 0 by omega]
  | succ i ih => rw [pow_succ]; exact ih.mul h

theorem divide (h : EvenBelow A d) (g : EvenBelow (A*B) d) (ha : A.coeff 0 ≠ 0) :
    EvenBelow B d := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ho
    have hh : EvenBelow B i := fun j hj => ih j hj (by omega)
    have he := g i hi ho
    rw [(h.lower hi.le).product hh ho,h i hi ho,zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left ha

theorem power (h : EvenBelow A d) (hd : d % 2 = 1) (p : ℕ) :
    (A^p).coeff d*A.coeff 0 = p*A.coeff d*(A.coeff 0)^p := by
  induction p with
  | zero => simp [coeff_one,show d ≠ 0 by omega]
  | succ p ih =>
    rw [pow_succ,(h.pow p).product h hd,pow_base,Nat.cast_succ]
    linear_combination A.coeff 0 * ih

end EvenBelow

theorem reflect_power (h : A.natDegree ≤ m) (p : ℕ) :
    Polynomial.reflect (p*m) (A^p) = Polynomial.reflect m A ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ,reflect_mul _ _
      (by rw [natDegree_pow]; exact Nat.mul_le_mul_left p h) h,ih]

theorem base_ne (h : A.natDegree = m) (hm : 0 < m) :
    (Polynomial.reflect m A).coeff 0 ≠ 0 := by
  rw [coeff_reflect,revAt_le (by omega),tsub_zero,← h,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro he; rw [he,natDegree_zero] at h; omega)

theorem first_odd {L : K[X]} (ha : A.coeff 0 ≠ 0) (hb : B.coeff 0 ≠ 0)
    (hp : EvenBelow A d) (hq : EvenBelow B d) (hd : d%2 = 1)
    (hl : L.natDegree < d)
    (he : ∀ i ≤ d, (B^q).coeff i = (A^p*L).coeff i) :
    q*B.coeff d*A.coeff 0 = p*A.coeff d*B.coeff 0 := by
  have hL : EvenBelow L d := by
    apply (hp.pow p).divide _ (by rw [pow_base]; exact pow_ne_zero p ha)
    intro i hi ho
    rw [← he i hi.le]
    exact hq.pow q i hi ho
  have h₀ := he 0 (Nat.zero_le _)
  rw [coeff_product] at h₀
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,tsub_zero,pow_base] at h₀
  have h₁ := he d le_rfl
  rw [(hp.pow p).product hL hd,coeff_eq_zero_of_natDegree_lt hl,mul_zero,add_zero] at h₁
  apply mul_right_cancel₀ (pow_ne_zero q hb)
  linear_combination -A.coeff 0 * (hq.power hd q) +
    B.coeff 0 * L.coeff 0 * (hp.power hd p) +
    A.coeff 0 * B.coeff 0 * h₁ - p*A.coeff d*B.coeff 0 * h₀

theorem Test.balance (h : Test p q A B) (ha : A.natDegree = 10) (hb : B.natDegree = 16)
    (hp : 0 < p) (hd : d % 2 = 1) (he : q*16+1 = p*10+d)
    (h₁ : EvenBelow (Polynomial.reflect 10 A) d)
    (h₂ : EvenBelow (Polynomial.reflect 16 B) d) :
    q*(Polynomial.reflect 16 B).coeff d*(Polynomial.reflect 10 A).coeff 0 =
      p*(Polynomial.reflect 10 A).coeff d*(Polynomial.reflect 16 B).coeff 0 := by
  obtain ⟨T,ht,ht',L,hL⟩ := h
  have hl := Poles.Square.quotient_bound (m := p*10) (n := d-1) (A := A^p) (B := B^q)
    (by rw [natDegree_pow,ha]) (by omega) (by rw [natDegree_pow,hb]; omega) ht hL
  refine first_odd (L := Polynomial.reflect (d-1) L)
    (base_ne ha (by decide)) (base_ne hb (by decide)) h₁ h₂ hd
    (lt_of_le_of_lt natDegree_reflect_le (by omega)) ?_
  intro i hi
  have hg := congrArg (fun W => Polynomial.reflect (q*16) W) hL
  rw [reflect_sub,reflect_power hb.le] at hg
  have hf : Polynomial.reflect (q*16) (A^p*L) =
      Polynomial.reflect 10 A^p*Polynomial.reflect (d-1) L := by
    rw [show q*16 = p*10+(d-1) by omega,reflect_mul _ _
      (by rw [natDegree_pow,ha]) hl,reflect_power ha.le]
  rw [hf] at hg
  rw [← hg,coeff_sub,coeff_reflect,revAt_le (by omega)]
  rcases hi.eq_or_lt with rfl|hi'
  · rw [show q*16-i = p*10-1 by omega,ht',sub_zero]
  rw [(degree_lt_iff_coeff_zero T _).mp ht _ (by omega),sub_zero]

end J2.FiveEight
