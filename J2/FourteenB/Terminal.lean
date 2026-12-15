module

public import J2.FourteenB.Origin

/-! # A ninth-degree block at its terminal scale gives a double root -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

section
variable {L : Type*} [Field L] [CharP L 5] {f : L[X]} {l d : L}

/-- The fourth and fifth coefficients alone force a double zero. -/
theorem ninth (hm : f.Monic) (hp : f.natDegree = 9) (h₈ : f.coeff 8 = 0)
    (h₇ : f.coeff 7 = 0) (h₆ : f.coeff 6 = 0) (h₅ : f.coeff 5 = 0)
    (h : f ∣ derivative f*(X^5+C l)-C d) : f.coeff 0 = 0 ∧ f.coeff 1 = 0 := by
  have h₉ := hm.coeff_natDegree
  rw [hp] at h₉
  have hq : (f-X^9).natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,coeff_X_pow,sub_eq_zero]
    by_cases hn : i ≤ 9
    · interval_cases i <;> norm_num [h₅,h₆,h₇,h₈,h₉]
    rw [coeff_eq_zero_of_natDegree_lt (by omega),ite_eq_right (by omega)]
  let M := X^5*derivative f+C l*derivative f-C d-C 9*(X^4*f)
  have hh : f ∣ M := by
    obtain ⟨A,hA⟩ := h
    refine ⟨A-C 9*X^4,?_⟩
    unfold M
    linear_combination hA
  have hM : M.natDegree ≤ 8 := by
    have h₁ : (derivative f).natDegree ≤ 8 := (natDegree_derivative_le _).trans (by omega)
    have h₂ : (derivative (f-X^9)).natDegree ≤ 3 := (natDegree_derivative_le _).trans (by omega)
    rw [show M = X^5*derivative (f-X^9)+C l*derivative f-C d-C 9*(X^4*(f-X^9)) by
      unfold M
      rw [map_sub,derivative_X_pow,Nat.cast_ofNat]
      ring]
    apply natDegree_sub_le_of_le (n:=8) (m:=8)
    · apply natDegree_sub_le_of_le (n:=8) (m:=8) _ (by simp)
      exact natDegree_add_le_of_le (n:=8) (m:=8)
        (natDegree_mul_le.trans (by rw [natDegree_X_pow];omega))
        (natDegree_mul_le.trans (by rw [natDegree_C];omega))
    exact natDegree_mul_le.trans (by
      rw [natDegree_C,zero_add]
      exact natDegree_mul_le.trans (by rw [natDegree_X_pow];omega))
  have hz := eq_zero_of_dvd_of_natDegree_lt hh (hM.trans_lt (by omega))
  have h₄ := congrArg (fun p => Polynomial.coeff p 4) hz
  have h₃ := congrArg (fun p => Polynomial.coeff p 5) hz
  simp only [M,coeff_sub,coeff_add,coeff_X_pow_mul',coeff_C_mul,coeff_C,coeff_zero] at h₄ h₃
  norm_num [coeff_derivative,h₅,h₆] at h₄ h₃
  constructor
  · exact h₄.resolve_left (by
      simpa using (show ((9:ℕ):L) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff L 5];decide))
  linear_combination -2*h₃-3*f.coeff 1*five L

end

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


structure Orders (r : Gauge O 2200) (P : O[X]) : Prop where
  second : LogBlock.Level (r.π^440) (P.coeff 7)
  third : LogBlock.Level (r.π^840) (P.coeff 6)
  fourth : LogBlock.Level (r.π^840) (P.coeff 5)

theorem retreat (w : Zoom 0 P Q b U) (hp : P.natDegree = 9)
    (hρ : w.ρ ∣ r.π^170) (hi : 170*(9-i) < k) (hk : r.π^k ∣ P.coeff i) :
    red (w.F.coeff i) = 0 := by
  have he : w.ρ^(9-i)*r.π ∣ r.π^k :=
    (mul_dvd_mul (pow_dvd_pow_of_dvd hρ _) (dvd_refl _)).trans
      (by rw [← pow_mul,← pow_succ];exact pow_dvd_pow _ hi)
  rw [w.first.coeff w.nz,hp] at hk
  exact cut_unit r.low ((mul_dvd_mul_iff_left (pow_ne_zero _ w.nz)).mp (he.trans hk))

variable [CharZero K] [CharP (ResidueField O) 5]

theorem terminal (s : Setup O) (w : Zoom 0 P Q (5*s.u) U) (hp : P.natDegree = 9)
    (hq : Q.natDegree = 5) (hc : P.coeff 8 = 0) (hd : red w.d ≠ 0)
    (h : Orders r P) : False := by
  have hl := w.level s.unit hd
  rw [hp,hq] at hl
  have hρ : w.ρ ∣ r.π^170 := by
    apply power_dvd (by decide : 0 < 13)
    rw [← pow_mul]
    exact hl.rev.trans (by rw [← r.step];exact pow_dvd_pow _ (by decide))
  obtain ⟨l,d,he⟩ := w.moving_remainder hq red (by rw [map_ofNat,five]) w.rz
  have h₈ : w.F.coeff 8 = 0 := by
    rw [w.first.coeff w.nz] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ w.nz)
  obtain ⟨h₀,h₁⟩ := ninth (w.first.monic.map red)
    (by rw [w.first.monic.natDegree_map,w.first.size,hp])
    (by rw [coeff_map,h₈,map_zero])
    (by rw [coeff_map];exact retreat w hp hρ (by decide) h.second.dvd)
    (by rw [coeff_map];exact retreat w hp hρ (by decide) h.third.dvd)
    (by rw [coeff_map];exact retreat w hp hρ (by decide) h.fourth.dvd) he
  rw [coeff_map] at h₀ h₁
  exact constant_unit w.block hd h₁ h₀

end J2.FourteenB
