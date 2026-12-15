module

public import J2.Fourteen.Motion

/-! # Reading the five scalar equations at the common width -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {f g w p R Z W : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

/-- Seven times the response of the omitted part of the seventh power. -/
def response {A : Type*} [CommRing A] (w : A[X]) (i : ℕ) : A :=
  ∑ j ∈ Finset.range i, (7*i-8*(j+1)-19:A)*(w^7).coeff (20+j)*w.coeff (i-(j+1))

theorem read_remainder (hr : ∀ i, 1 ≤ i → R.coeff i = μ * (w^7).coeff (19+i))
    (i : ℕ) : (remainder w R).coeff i =
      (7*i-19)*R.coeff 0*w.coeff i + μ*response w i := by
  have he : remainder w R = C 7*(R*GD.radial w)-C 19*(R*w)-GD.radial R*w := by
    rw [remainder,map_ofNat,map_ofNat]; ring
  rw [he,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => R.coeff u*(GD.radial w).coeff v),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => R.coeff u*w.coeff v),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => (GD.radial R).coeff u*w.coeff v)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ',response,Finset.mul_sum,add_comm]
  congr 1
  · simp only [radial_coeff,Nat.cast_zero,Nat.sub_zero]; ring
  apply Finset.sum_congr rfl
  intro j hj
  rw [radial_coeff,radial_coeff,hr _ (by omega),show 19+(j+1) = 20+j by omega,
    Nat.cast_sub (Finset.mem_range.mp hj),Nat.cast_succ]
  ring

def takeRow (w : K[X]) (v c d : K) (i : ℕ) :=
  4*v^2*(3-i)*(11-4*i)*w.coeff i +
    (2*v*c*(4-i)*(15-4*i)+2*d*(4-i))*(if 1 ≤ i then w.coeff (i-1) else 0) +
    c^2*(4-i)*(5-i)*(if 2 ≤ i then w.coeff (i-2) else 0)

theorem read_motion (w : K[X]) (v c d : K) (i : ℕ) :
    (motion w v c d).coeff i = takeRow w v c d i := by
  have he : motion w v c d =
      C (4*v^2)*lower (turn w) + C (2*v*c)*(X*lower (turn w)) +
        C (c^2)*(X*lower (slide w)) + C (2*d)*slide w := by
    simp only [motion,map_mul,map_pow,map_ofNat]; ring
  rw [he,takeRow]
  unfold slide lower turn
  simp only [show (3:K[X]) = C 3 by rw [map_ofNat],show (11:K[X]) = C 11 by rw [map_ofNat],
    show (4:K[X]) = C 4 by rw [map_ofNat]]
  match i with
  | 0 | 1 | i+2 =>
    simp only [coeff_add,coeff_C_mul,coeff_sub,radial_coeff,coeff_X_mul,coeff_X_mul_zero]
    norm_num
    ring

def FiveRows (w : K[X]) (v c d μ : K) : Prop :=
  ∀ i : ℕ, i ≤ 5 → 133*takeRow w v c d i+(7*i-19)*924*v^2*w.coeff i+19*μ*response w i = 0

variable [CharZero K]

theorem Packet.rows (h : Packet f W Z v c d) (hj : Jet 1 4 25 f w) :
    FiveRows w v c d (W.coeff 0) := by
  obtain ⟨R,hr,he⟩ := h.motion hj
  have he' (i : ℕ) (hi : i ≤ 5) := X_pow_dvd_iff.mp he i (by omega)
  simp only [coeff_add,show (7:K[X]) = C 7 by rw [map_ofNat],coeff_C_mul,
    read_motion,read_remainder hr] at he'
  have h₀ := he' 0 (by decide)
  have hw : w.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hj.value]
  norm_num [takeRow,response,hw] at h₀
  intro i hi
  linear_combination 19*he' i hi+(7*(i:K)-19)*w.coeff i*h₀

omit [CharZero K] in
theorem response_one (hw : w.coeff 0 = 1) : response w 1 = -20*(w^7).coeff 20 := by
  norm_num [response,hw]

theorem FiveRows.nonzero (h : FiveRows w v c d μ)
    (hv : v ≠ 0) (hw : w.coeff 5 ≠ 0) : μ ≠ 0 := by
  rintro rfl
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  norm_num [takeRow] at h₄ h₅
  have he : w.coeff 4 = 0 := by
    apply (mul_eq_zero.mp (show (10976*v^2)*w.coeff 4 = 0 by linear_combination h₄)).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv)
  rw [he] at h₅
  apply mul_ne_zero (mul_ne_zero (by norm_num : (24360:K) ≠ 0) (pow_ne_zero 2 hv)) hw
  linear_combination h₅

end J2.Fourteen
