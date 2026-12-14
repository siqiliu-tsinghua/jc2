module

public import J2.Ninefold.Deviation

/-! # The twenty missing coefficients to first order in a common deviation -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] {z t : A}
    {U E : Polynomial A} {i : ℕ}

def lin {K : Type*} [Field K] (q : ℕ) (a : ℕ → ℤ) (v : K) (e : ℕ → K) (i : ℕ) :=
  ((conv a kFive i/11:ℤ):K)*v + (q:K)*
    ∑ j ∈ Finset.range (i+1), (a j:K)*e (i-j)

abbrev coeffs (E : Polynomial A) (i : ℕ) := residue A (E.coeff i)

namespace Deviation
variable (h : Deviation U E z t)
include h

theorem reduce {v w : A} {c : ℤ} (he : (11:A)*c+z*v+z^2*w = 0) :
    (c:ResidueField A)*residue A t+residue A v = 0 := by
  have hh : (c:A)*t+v+z*w = 0 := by
    apply mul_left_cancel₀ h.nz
    rw [h.prime] at he
    linear_combination he
  simpa [h.small] using congrArg (residue A) hh

theorem lin_row {q : ℕ} {a : ℕ → ℤ} {M W : Polynomial A} (hm : Rows M a)
    (he : (series kFive+C z*E)^q =
      M*series kFive+C z*((q:Polynomial A)*(M*E))+C (z^2)*W)
    (hc : conv a kFive i = 11*(conv a kFive i/11)) (hi : i < 22)
    (hz : (U^q).coeff i = 0) :
    lin q a (residue A t) (coeffs E) i = 0 := by
  rw [(h.agree.pow q).coeff hi,he,coeff_add,coeff_add,(hm.mul (coeff_series _)) i hi,
    hc,Int.cast_mul,Int.cast_ofNat,coeff_C_mul,coeff_C_mul] at hz
  have hl := h.reduce hz
  rw [coeff_natCast_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => M.coeff j*E.coeff k),map_mul,map_natCast,map_sum] at hl
  unfold lin
  refine Eq.trans ?_ hl
  congr 2
  exact Finset.sum_congr rfl (fun j hj => by
    rw [Finset.mem_range] at hj
    rw [map_mul,hm _ (by omega),map_intCast])

theorem square_row (hi : 10 ≤ i) (hl : i < 22) (hz : (U^2).coeff i = 0) :
    lin 2 kFive (residue A t) (coeffs E) i = 0 := by
  refine h.lin_row (coeff_series kFive) (W := E^2) ?_ (high_square hi hl) hl hz
  rw [map_pow,Nat.cast_ofNat]
  ring

theorem cube_row (hi : 14 ≤ i) (hl : i < 22) (hz : (U^3).coeff i = 0) :
    lin 3 square (residue A t) (coeffs E) i = 0 := by
  refine h.lin_row sq_rows (W := 3*series kFive*E^2+C z*E^3) ?_ (high_cube hi hl) hl hz
  rw [map_pow,Nat.cast_ofNat]
  ring

theorem initial (h₀ : U.coeff 0 = 1) (h₁ : U.coeff 1 = 5) :
    coeffs E 0 = 0 ∧ coeffs E 1 = 0 := by
  have he := h.coeff (by decide : 0 < 22)
  have hf := h.coeff (by decide : 1 < 22)
  norm_num [h₀,h₁,kFive,h.nz] at he hf
  simp [coeffs,he,hf]

end Deviation

end J2.Ninefold
