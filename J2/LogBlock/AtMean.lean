module

public import J2.LogBlock.AtZero

/-! # The terminal remainder at a moving quintic, over a truncated ring -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

open Good

theorem stretch_constant (φ : O →+* R) (ha : φ a = 0) (P : O[X]) :
    (stretch a P).map φ = C (φ (P.coeff 0)) := by
  ext i
  rw [coeff_map,stretch_coeff,map_mul,map_pow,ha,coeff_C]
  split
  · subst i;rw [pow_zero,mul_one]
  rw [zero_pow (by omega),mul_zero]

variable [CharZero K]

theorem Block.moving_support [CharP (ResidueField O) 5] (h : Block 0 P Q b U)
    (hi : ¬5 ∣ i) : 5 ∣ Q.coeff i := by
  obtain ⟨L,hl,_⟩ := h.reduced
  have hx : -(C 4*(X*derivative Q)) = C 5*(X*L) := by
    rw [map_ofNat,map_ofNat]
    simp only [Nat.cast_zero,zero_mul,pow_zero,mul_one] at hl
    linear_combination X*hl
  have he := congrArg (fun p => Polynomial.coeff p i) hx
  rw [coeff_neg,coeff_C_mul,coeff_C_mul,radial_coeff] at he

  have hn (j : ℕ) (hj : ¬ 5 ∣ j) : IsUnit (j:O) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff _ 5]
    exact hj
  have hu : IsUnit (4:O) := by simpa using hn 4 (by decide)
  apply (hn i hi).dvd_mul_left.mp
  apply hu.dvd_mul_left.mp
  exact ⟨-(X*L).coeff i,by linear_combination -he⟩

theorem Zoom.quintic [CharP (ResidueField O) 5] (z : Zoom 0 P Q b U)
    (hq : Q.natDegree = 5) (φ : O →+* R) (h₅ : φ 5 = 0) :
    z.G.map φ = X^5+C (φ (z.G.coeff 0)) := by
  have hg := z.second.size.trans hq
  have h₀ (i : ℕ) (hi : ¬ 5 ∣ i) : φ (z.G.coeff i) = 0 := by
    obtain ⟨x,hx⟩ := z.block.moving_support hi
    rw [hx,map_mul,h₅,zero_mul]
  ext i
  rw [coeff_map,coeff_add,coeff_X_pow,coeff_C]
  rcases lt_trichotomy i 5 with hi|rfl|hi
  · rw [ite_eq_right hi.ne,zero_add]
    split
    · subst i;rfl
    exact h₀ i (by omega)
  · rw [ite_eq_left rfl,ite_eq_right (by decide : 5 ≠ 0),add_zero,← hg,
      z.second.monic.coeff_natDegree,map_one]
  rw [ite_eq_right hi.ne',ite_eq_right (by omega),zero_add,
    coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi),map_zero]

theorem Zoom.moving_remainder [CharP (ResidueField O) 5] (z : Zoom 0 P Q b U)
    (hq : Q.natDegree = 5) (φ : O →+* R) (h₅ : φ 5 = 0) (hρ : φ z.ρ = 0) :
    ∃ l k : R, z.F.map φ ∣ derivative (z.F.map φ)*(X^5+C l)-C k := by
  obtain ⟨L,_,hl⟩ := z.block.reduced
  have he := congrArg (Polynomial.map φ) hl
  rw [pow_zero,one_mul,Polynomial.map_add,Polynomial.map_mul,← derivative_map,
    Polynomial.map_mul,Polynomial.map_mul,map_C,stretch_constant φ hρ,← map_mul,
    z.quintic hq φ h₅] at he
  exact ⟨φ (z.G.coeff 0),φ z.d*φ (U.coeff 0), -(L.map φ),by linear_combination he⟩

end J2.LogBlock
