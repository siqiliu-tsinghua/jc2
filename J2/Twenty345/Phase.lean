module

public import J2.Twenty345.Pairs

/-! # Bounds for the phase at opposite sides of a collision -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {g : ℕ}

theorem shape_size {n d l : ℕ} (h : Shape t m n d l g) : size t m + 2 =
    2*n+6*d+3*l ∨ n = 0 := by
  have he := sum_exponent h.upper
  rw [shape_total h,h.triples] at he
  unfold size
  omega

theorem div_step {r : A} (he : u = d^(t.card-1)*v) (hc : 4 ≤ t.card)
    (h : r ∣ 5*v^2) : d^6*r ∣ 5*u^2 := by
  rw [he,mul_pow,← pow_mul,mul_left_comm]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) h

namespace Patch
variable (h : Patch s x m u)
include h

theorem extra_gap (hu : u ∣ 5) {j : ι} (hj : j ∈ s) (hm : m j = 0)
    (hi : i ∈ s) (hn : i ≠ j) : IsUnit (x i-x j) := by
  have hh := h.extra hj hm
  have hp : (5:A) ≠ 0 := left_ne_zero_of_mul (hh.ne_zero_iff.mpr h.ne)
  have hg : gap s x j ∣ 1 :=
    (mul_dvd_mul_iff_left hp).mp (by rw [mul_one]; exact hh.dvd.trans hu)
  rw [← neg_sub (x j)]
  apply IsUnit.neg
  exact isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun k => x j-x k) (Finset.mem_erase.mpr ⟨hn,hi⟩))
    (isUnit_iff_dvd_one.mpr hg)

theorem clock_lower [CharP (ResidueField A) 5] (hu : u ∣ 5) (hi : i ∈ s) (hm : m i = 3) : u^2 ∣ phase s x m i := by
  obtain ⟨V,hV,hv⟩ := h.clock
  have hd := (associated_mul_unit_right u _ (hV.unit (x i))).dvd
  rw [← hv i hi] at hd
  have ha : IsUnit ((sign m i : ℤ):A) := by
    apply five_int
    rw [sign,hm]
    decide
  have hx : u ∣ gap s x i := hd.trans (associated_unit_mul_left _ _ ha).dvd
  refine dvd_trans (pow_dvd_pow_of_dvd hx 2) ?_
  rw [gap,← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  by_cases hz : m j = 0
  · exact ((h.extra_gap hu hj hz hi hn.symm).pow _).dvd
  apply pow_dvd_pow
  simp only [Function.comp_apply,exponent]
  split <;> omega

theorem clock_upper (h₂ : num s m 2 = 0) (hi : i ∈ s) :
    phase s x m i ∣ u^3 := by
  obtain ⟨V,hV,hv⟩ := h.clock
  have hd := (associated_mul_unit_right u _ (hV.unit (x i))).symm.dvd
  rw [← hv i hi] at hd
  have hx : gap s x i ∣ u := (dvd_mul_left ..).trans hd
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd hx 3)
  rw [gap,← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  have hh := Finset.mem_of_mem_erase hj
  have he : m j ≠ 2 := fun e => (Nat.ne_of_gt
    (Finset.card_pos.mpr ⟨j,mem_fibre.mpr ⟨hh,e⟩⟩)) h₂
  have := h.upper j hh
  apply pow_dvd_pow
  simp only [Function.comp_apply,exponent]
  split <;> omega

end Patch

end J2.Twenty345
