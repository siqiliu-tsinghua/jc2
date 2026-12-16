module

public import J2.AxisEight.Rigid

/-! # Eliminating a quadratic initial form at a genuine pole -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

def oddThree (k u : K) : K[X] := C 2*(X+C k)^3 + C (3*u)*(X+C k)
def oddFive (k u : K) : K[X] := C 8*(X+C k)^5 +
  (C (20*u)*(X+C k)^3 + C (15*u^2)*(X+C k))

theorem odd_three_br (k u : K) : br 2 3 (square k u) (oddThree k u) = C (6*u^2) := by
  norm_num [br,square,oddThree,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem odd_five_br (k u : K) : br 2 5 (square k u) (oddFive k u) = C (30*u^3) := by
  norm_num [br,square,oddFive,derivative_pow,derivative_mul,map_ofNat]
  ring

variable [CharZero K]

theorem odd_three (hf : f = C a*square k u) (ha : a ≠ 0) (hu : u ≠ 0)
    (hd : f.natDegree = 2) (hg : br 2 3 f g = 0) : g = 0 := by
  have ht : (oddThree k u).natDegree = 3 := by
    rw [oddThree,natDegree_add_eq_left_of_natDegree_lt _] <;>
      rw [natDegree_C_mul (a := 2) (by norm_num),natDegree_pow,natDegree_X_add_C]
    compute_degree!
  rw [hf,br_factor] at hg
  apply vanish (by decide) (by decide) (degree_scaled ha hf hd) ht _ _
    ((mul_eq_zero.mp hg).resolve_left (C_ne_zero.mpr ha))
  · rw [odd_three_br,natDegree_C]
  rw [odd_three_br]
  exact C_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))

theorem odd_five (hf : f = C a*square k u) (ha : a ≠ 0) (hu : u ≠ 0)
    (hd : f.natDegree = 2) (hg : br 2 5 f g = 0) : g = 0 := by
  have ht : (oddFive k u).natDegree = 5 := by
    rw [oddFive,natDegree_add_eq_left_of_natDegree_lt _] <;>
      rw [natDegree_C_mul (by norm_num),natDegree_pow,natDegree_X_add_C]
    compute_degree!
  rw [hf,br_factor] at hg
  apply vanish (by decide) (by decide) (degree_scaled ha hf hd) ht _ _
    ((mul_eq_zero.mp hg).resolve_left (C_ne_zero.mpr ha))
  · rw [odd_five_br,natDegree_C]
  rw [odd_five_br]
  exact C_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))

theorem quadratic_block (hp : Floor P 2) (hq : Floor Q 2)
    (hf : form P 2 = C a*square k u) (ha : a ≠ 0) (hu : u ≠ 0) (hd : (form P 2).natDegree = 2)
    (hj : jac P Q = MvPolynomial.C J*x K^6) (hn : J ≠ 0) : False := by
  obtain ⟨s,hs⟩ := hp.strip (i := 1) hq (by decide) (by decide) hd hj (by decide)
  have js := (cut_jac P Q s 1).trans hj
  have h₃ := hp.source hs js (by decide)
  rw [ite_eq_right (by decide)] at h₃
  have ht := hs.grow (odd_three hf ha hu hd h₃)
  obtain ⟨t,ht⟩ := hp.strip (i := 2) ht (by decide) (by decide) hd js (by decide)
  have jt := (cut_jac P _ t 2).trans js
  have h₅ := hp.source ht jt (by decide)
  rw [ite_eq_right (by decide)] at h₅
  exact hp.block (i := 3) (ht.grow (odd_five hf ha hu hd h₅)) (by decide) (by decide)
    hd jt hn (by decide)

end J2.AxisEight
