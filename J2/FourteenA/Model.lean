module

public import J2.FourteenA.Low

/-! # The degree-ten correction in the ring of characteristic twenty-five -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

def model (a u v : R) : R[X] :=
  1 + C (10*a^1)*X^1 + C (20*a^2)*X^2 + C (20*a^3)*X^3 +
    C (10*a^4)*X^4 + C u*X^5 + C (5*a^1*u)*X^6 + C (10*a^2*u)*X^7 +
    C (10*a^3*u)*X^8 + C (5*a^4*u)*X^9 + C v*X^10

set_option maxHeartbeats 800000 in
theorem determined [CharP R 25] (hd : w.natDegree ≤ 10) {u v : R}
    (h10 : w.coeff 10 = 1) (h5 : w.coeff 5 = u) (h0 : w.coeff 0 = v)
    (hs : ∀ i, ¬5 ∣ i → ((X+C a)*derivative w).coeff i = 0) :
    reflect 10 w = model a u v := by
  have hz : (25:R) = 0 := by simpa using CharP.cast_eq_zero R 25
  have he (i : ℕ) (hi : ¬5 ∣ i) :
      (i:R)*w.coeff i+a*(w.coeff (i+1)*(i+1)) = 0 := by
    simpa only [add_mul,coeff_add,LogBlock.radial_coeff,coeff_C_mul,coeff_derivative] using hs i hi
  have h9 : w.coeff 9 = 10*a^1 := by
    have ht := he 9 (by decide)
    norm_num [h10] at ht
    linear_combination 14*ht-(5*w.coeff 9+6*a^1)*hz
  have h8 : w.coeff 8 = 20*a^2 := by
    have ht := he 8 (by decide)
    norm_num [h9] at ht
    linear_combination 22*ht-(7*w.coeff 8+80*a^2)*hz
  have h7 : w.coeff 7 = 20*a^3 := by
    have ht := he 7 (by decide)
    norm_num [h8] at ht
    linear_combination 18*ht-(5*w.coeff 7+116*a^3)*hz
  have h6 : w.coeff 6 = 10*a^4 := by
    have ht := he 6 (by decide)
    norm_num [h7] at ht
    linear_combination 21*ht-(5*w.coeff 6+118*a^4)*hz
  have h4 : w.coeff 4 = 5*a^1*u := by
    have ht := he 4 (by decide)
    norm_num [h5] at ht
    linear_combination 19*ht-(3*w.coeff 4+4*a^1*u)*hz
  have h3 : w.coeff 3 = 10*a^2*u := by
    have ht := he 3 (by decide)
    norm_num [h4] at ht
    linear_combination 17*ht-(2*w.coeff 3+14*a^2*u)*hz
  have h2 : w.coeff 2 = 10*a^3*u := by
    have ht := he 2 (by decide)
    norm_num [h3] at ht
    linear_combination 13*ht-(1*w.coeff 2+16*a^3*u)*hz
  have h1 : w.coeff 1 = 5*a^4*u := by
    have ht := he 1 (by decide)
    norm_num [h2] at ht
    linear_combination 1*ht-(0*w.coeff 1+1*a^4*u)*hz
  ext i
  by_cases hi : i ≤ 10
  · rw [coeff_reflect,revAt_le hi,model]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_one]
    interval_cases i <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_reflect_le.trans_lt
    ((max_le le_rfl hd).trans_lt (not_le.mp hi))),model]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_one]
  simp only [ite_eq_right (show i ≠ 0 by omega),
    ite_eq_right (show i ≠ 1 by omega),
    ite_eq_right (show i ≠ 2 by omega),
    ite_eq_right (show i ≠ 3 by omega),
    ite_eq_right (show i ≠ 4 by omega),
    ite_eq_right (show i ≠ 5 by omega),
    ite_eq_right (show i ≠ 6 by omega),
    ite_eq_right (show i ≠ 7 by omega),
    ite_eq_right (show i ≠ 8 by omega),
    ite_eq_right (show i ≠ 9 by omega),
    ite_eq_right (show i ≠ 10 by omega),zero_add]

section
variable {K : Type*} [Field K] [CharZero K] {O : ValuationSubring K}
    [CharP (ResidueField O) 5] {s : Setup O} {t : ResidueField O}
variable (h : Data s t)

local notation "ψ" => proj h.a 20

theorem Data.high : s.f.map ψ = (1+C (ψ h.a)*X)*model (ψ h.a) (ψ (h.P.coeff 5)) (ψ (h.P.coeff 0)) := by
  let := h.high_char
  rw [h.forward,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    map_C,map_X,← reflect_map]
  congr 1
  refine determined ((natDegree_map_le.trans h.degree.le)) ?_ (coeff_map ..) (coeff_map ..) ?_
  · rw [coeff_map,← h.degree,h.monic.coeff_natDegree,map_one]
  intro i hi
  have hh := h.high_silent hi
  rw [Polynomial.map_mul,Polynomial.map_add,map_X,map_C,← derivative_map] at hh
  exact hh

end

end J2.FourteenA
