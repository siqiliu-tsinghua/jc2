module

public import J2.ThreeEightyNine.EightGather
public import J2.ThreeEightyNine.EightMother

/-! # Reading each of the three leading polar coefficients at a heavy root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open ClockReduction

omit [CharZero K] [IsAlgClosed K] in
theorem Mother.root (h : Mother f F L W c) (hz : z ∈ group f 8) : F.eval z = 0 := by
  rw [h.roots]
  exact sites_eval id hz

omit [CharZero K] [IsAlgClosed K] in
theorem Mother.cut (h : Mother f F L W c) (hz : z ∈ group f 8) :
    ∃ D : K[X], F = (X-C z)*D ∧ D.eval z = (derivative F).eval z ∧
      D.eval z ≠ 0 ∧ L.eval z ≠ 0 ∧ ∀ w ∈ group f 8, w ≠ z → (X-C w) ∣ D := by
  obtain ⟨D,hD⟩ := (dvd_iff_isRoot.mpr (show F.IsRoot z from h.root hz))
  have he : D.eval z = (derivative F).eval z := by rw [hD]; simp
  have hh := h.at_root hz
  rw [← he] at hh
  have ht := hh.trans_ne h.ne
  refine ⟨D,hD,he,right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht)),
    right_ne_zero_of_mul (left_ne_zero_of_mul ht),?_⟩
  intro w hw hn
  have hv := h.root hw
  rw [hD,eval_mul,eval_sub,eval_X,eval_C] at hv
  exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hn))

namespace Three

theorem trace (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (hz : z ∈ group f 8) {r : ℕ} (hr : r ≤ 2) :
    Octuple.Trace (initialCol (center z P) 1 3 16) (initialCol (center z Q) 1 3 24)
      ((derivative F).eval z ^ (1+3*r)) (3*r) ((numer T F r).eval z) := by
  obtain ⟨D,hD,he,_,_,ho⟩ := h.cut hz
  have hv := g.local_value ((X-C z)^(3*r)*D^(1+3*r)) hr hz
    (fun w hw hn => dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (ho w hw hn) _) _)
  obtain ⟨a,_,ha,ht⟩ := g.weighted ((mem_group (by decide : 0 < 8)).mp hz)
    _ (by omega : 3*r ≤ 8) hv
  rw [eval_pow,← ha (by omega)] at ht
  rw [← he,numer,hD,mul_pow,show (X-C z)^(1+3*r) = (X-C z)*(X-C z)^(3*r) by
    rw [pow_add,pow_one],mul_assoc,Moment.numerator_eval]
  exact ht

theorem full_denominator (g : Three P Q R T f J p n) (h : Mother f F L W c)
    {r : ℕ} (hr : r ≤ 2) (G : K[X]) : row T (3+r) (F^(1+3*r)*G) = 0 := by
  apply g.zero_row hr
  intro w hw
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
    (dvd_iff_isRoot.mpr (show F.IsRoot w from h.root hw)) _) _

end Three

end J2.ThreeEightyNine.Eights
