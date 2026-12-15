module

public import J2.FourteenA.Sparse

/-! # Eliminating the unknown inverse from the correction to the degree-ten factor -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

namespace Data
variable (h : Data s t)
local notation "φ" => proj h.a 5
local notation "ψ" => proj h.a 20

theorem forward : s.f = (1+C h.a*X)*reflect 10 h.P := by
  have he := h.form
  rw [Setup.F] at he
  rw [← reflect_reflect (N := 11) (p := s.f),he,show 11 = 1+10 by rfl,
    reflect_mul _ _ (natDegree_X_add_C _).le h.degree.le,reflect_add,
    reflect_one_X,reflect_C,pow_one]

theorem low_char : CharP (LogBlock.Cut h.a 5) 5 :=
  char5 h.ra (by decide) ((pow_dvd_pow h.a (by decide : 5 ≤ 15)).trans ⟨_,h.step⟩)

theorem nz [CharZero K] : h.a ≠ 0 := by
  intro hz
  have he := h.step
  rw [hz,zero_pow (by decide : 15 ≠ 0),zero_mul] at he
  norm_num at he

theorem high_char [CharZero K] : CharP (LogBlock.Cut h.a 20) 25 :=
  char25_of_step h.ra h.nz h.rd h.step (by decide) (by decide)

theorem drop : derivative (h.P.map φ) = 0 := by
  let := h.low_char
  have hv : (5:LogBlock.Cut h.a 5) = 0 := by simpa using CharP.cast_eq_zero (LogBlock.Cut h.a 5) 5
  rw [derivative_map,h.deriv,Polynomial.map_mul,map_C,map_mul,map_ofNat,hv,zero_mul,map_zero,zero_mul]

theorem low_g : s.G.map φ = X^14 := by
  let := h.low_char
  let := cut_nontrivial h.ra (by decide : 0 < 5)
  rw [Setup.G,← reflect_map,← reflect_one]
  congr 1
  apply (s.stem.map φ).companion5
  rw [h.forward,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,
    Polynomial.map_one,← reflect_map]
  exact fifth_law (upper ((h.monic.natDegree_map _).trans h.degree)
    (h.monic.map _) h.drop) (nil h.a 5)

variable [CharZero K] [CharP (ResidueField O) 5]

theorem degree_V : h.V.natDegree ≤ 9 := by
  have hd := natDegree_derivative_le h.P
  rw [h.deriv,natDegree_C_mul s.ne,h.degree] at hd
  exact hd

theorem aligned : derivative (((X+C h.a)*h.V).map φ) = 0 := by
  let := h.low_char
  let := cut_nontrivial h.ra (by decide : 0 < 5)
  have hv := map_dvd (Polynomial.mapRingHom φ) h.inverse
  change h.P.map φ ∣ (_:O[X]).map φ at hv
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,
    Polynomial.map_one,h.low_g] at hv
  rw [Polynomial.map_mul,Polynomial.map_add,map_C,map_X]
  exact silent_inverse (h.monic.map φ) ((h.monic.natDegree_map _).trans h.degree)
    h.drop (natDegree_map_le.trans h.degree_V) hv

theorem high_silent (hi : ¬5 ∣ i) :
    (((X+C h.a)*derivative h.P).map ψ).coeff i = 0 := by
  let := h.low_char
  have hl := silent h.aligned hi
  rw [coeff_map] at hl
  have hu := raise_five h.step hl
  change (5:LogBlock.Cut h.a 20)*ψ (((X+C h.a)*h.V).coeff i) = 0 at hu
  rw [h.deriv,mul_left_comm,coeff_map,coeff_C_mul,map_mul,map_mul,map_ofNat,mul_right_comm,
    hu,zero_mul]

end Data

end J2.FourteenA
