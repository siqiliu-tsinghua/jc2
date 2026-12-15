module

public import J2.FourteenA.Double
public import J2.FourteenA.Values
public import J2.Fourteen.Integral
public import J2.LogBlock.Lead

/-! # The remaining equation at weight nineteen for the first family -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

theorem Values.eliminate [CharP R 25] {u v z y : R}
    (h : Values w a u v) (ha : a^20 = 0) (hb : 5*a^5 = 0)
    (he : elim w (a^16*z) y 1 = 0) (hl : 6384*w.coeff 4*y+a₂ w*(a^16*z)+b₂ w = 0) :
    5*a^4*v*(v+u^2) = 0 := by
  have hz : (25:R) = 0 := by simpa using CharP.cast_eq_zero R 25
  rw [elim,h.k₁,h.k₂,h.a0,h.a1,h.b0,h.b1] at he
  rw [h.k₄,h.a2,h.b2] at hl
  linear_combination 3*a^2*he - 57456*hl + 31601*a^4*v*(v+u^2)*hz +
    725382*a*z*ha + 172368*a^11*u*z*hb

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

variable [CharZero K] [CharP (ResidueField O) 5] (h : Data s t)
local notation "ψ" => proj h.a 20

omit [CharZero K] [CharP (ResidueField O) 5] in
theorem Data.five_drop : 5*ψ h.a^5 = 0 := by
  rw [← map_pow,← map_ofNat ψ,← map_mul,vanish,h.step]
  exact ⟨h.d,by ring⟩

theorem Data.values : Values (s.w.map ψ) (ψ h.a) (ψ (h.P.coeff 5)) (ψ (h.P.coeff 0)) := by
  let := h.high_char
  apply FourteenA.values (LogBlock.nil h.a 20) h.five_drop
  exact Sheet.fits25 (q:=point (ψ h.a) (ψ (h.P.coeff 5)) (ψ (h.P.coeff 0))) (d:=20)
    (LogBlock.nil h.a 20) ((ten_run ..).trans h.high.symm) (s.stem.map ψ) verified

omit [CharZero K] [CharP (ResidueField O) 5] in
theorem Data.residual :
    red (h.P.coeff 5) = 1 ∧ red (h.P.coeff 0) = t := by
  rw [← coeff_map,← coeff_map,h.reduction]
  simp [coeff_X_pow,coeff_C]

theorem Data.negative : ∃ z y : O,
    elim s.w (h.a^16*z) y 1 = 0 ∧
    6384*s.w.coeff 4*y+a₂ s.w*(h.a^16*z)+b₂ s.w = 0 := by
  have hk := h.values.k₄
  rw [coeff_map] at hk
  obtain ⟨hn,hd⟩ := cut_lead h.nz h.ra (by decide : 4 < 20)
    (by rw [map_one];exact one_ne_zero : red (1:O) ≠ 0) (b := s.w.coeff 4)
    (by rw [map_one,mul_one,hk])
  apply s.test.integral hn _ (hd.trans (pow_dvd_pow h.a (by decide))) _
  · apply (mul_dvd_mul hd (dvd_refl (h.a^16))).trans
    rw [← pow_add,← vanish,← response_map]
    exact h.values.off
  · apply hd.trans
    apply cut_dvd (c:=15*h.P.coeff 0*(h.P.coeff 0+h.P.coeff 5^2)) (by decide : 4 ≤ 20)
    rw [← b₂_map,h.values.b2]
    simp only [map_add,map_ofNat,map_pow,map_mul]
    ring

include h in
theorem Data.restrict : t*(t+1) = 0 := by
  let := h.high_char
  obtain ⟨z,y,he,hl⟩ := h.negative
  have hn := h.values.eliminate (z:=ψ z) (y:=ψ y) (LogBlock.nil h.a 20) h.five_drop
    (by rw [← map_pow,← map_mul,← map_one ψ,elim_map,he,map_zero])
    (by rw [coeff_map,a₂_map,b₂_map,← map_pow,← map_mul,← map_mul,← map_ofNat ψ,
      ← map_mul,← map_mul,← map_add,← map_add,hl,map_zero])
  have hr : red (h.d*(h.P.coeff 0*(h.P.coeff 0+h.P.coeff 5^2))) = 0 := by
    apply cut_read h.nz h.ra (by decide : 19 < 20)
    rw [← map_ofNat ψ,h.step,map_mul,map_pow] at hn
    simp only [map_mul,map_pow,map_add]
    linear_combination hn
  rw [map_mul,map_mul,map_add,map_pow,h.residual.1,h.residual.2,one_pow] at hr
  exact (mul_eq_zero.mp hr).resolve_left h.rd

theorem nonzero [IsAlgClosed K] (s : Setup O) (hf : s.f.map red = sparse 1 t) (ht : t ≠ 0) : False := by
  obtain ⟨h⟩ := decompose s hf ht
  exact h.distinct (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h.restrict).resolve_left ht))

end J2.FourteenA
