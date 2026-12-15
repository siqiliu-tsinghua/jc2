module

public import J2.FourteenC.Ratio

/-! # Two consequences of the square relation at the cubic residue -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {a b c d e t z : R}

variable {y : R} [CharP R 5]

theorem Adjusted.slope (h : Adjusted w y b d c) (h₁ : w.coeff 1 = 2*a) (hb : b = 0) :
    4*y^2-2*a*y+3*w.coeff 2 = 0 := by
  have hz : (5:R) = 0 := by simpa using CharP.cast_eq_zero R 5
  have he := h.first
  rw [a₁,h₁,hb] at he
  linear_combination he + (-478*y^2+638*a*y+114*w.coeff 2-364*a^2)*hz

theorem Adjusted.axis (h : Adjusted w y b d c) (hy : IsUnit y)
    (h₁ : w.coeff 1 = 2*a) (h₃ : w.coeff 3 = 0) (hb : b = 0) (hd : d = 0) :
    w.coeff 2 = a^2 := by
  have hz : (5:R) = 0 := by simpa using CharP.cast_eq_zero R 5
  have he := h.next
  rw [a₀,h₁,h₃,hd] at he
  have hn : a*y-w.coeff 2 = 0 := by
    apply hy.mul_right_eq_zero.mp
    linear_combination 3*he + (-1915*a*y^2+1915*w.coeff 2*y-546*a*w.coeff 2)*hz
  have hh : a-y = 0 := by
    apply hy.mul_right_eq_zero.mp
    linear_combination h.slope h₁ hb + 3*hn - y^2*hz
  rw [← sub_eq_zero.mp hn,← sub_eq_zero.mp hh,pow_two]

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable {W : O[X]} [CharP (ResidueField O) 5]

theorem Adjusted.unit (h : Adjusted W y b d c) (h₁ : red (W.coeff 1) = 2)
    (h₂ : red (W.coeff 2) = 1) (hb : red b = 0) : IsUnit y := by
  rw [← residue_ne_zero_iff_isUnit]
  intro hz
  have he := (h.map red).slope (a:=1) (by rw [coeff_map,h₁,mul_one]) hb
  rw [coeff_map,h₂,hz] at he
  apply one_ne_zero (α := E)
  linear_combination 2*he-five E

theorem Adjusted.drop (h : Adjusted W y b d c) (hy : IsUnit y) (hc : red c = 0) :
    5 ∣ W.coeff 4 := by
  have hu : IsUnit (6384*y-c) := by
    have hh : IsUnit (6384:O) := by simpa using number_unit O (n:=6384) (by decide)
    rw [← residue_ne_zero_iff_isUnit,map_sub,hc,sub_zero]
    exact (residue_ne_zero_iff_isUnit _).mpr (hh.mul hy)
  apply hu.dvd_mul_right.mp
  refine ⟨-7*(261*W.coeff 5-13*W.coeff 1*W.coeff 4),?_⟩
  have he := h.last
  unfold a₂ at he
  linear_combination he

end J2.FourteenC
