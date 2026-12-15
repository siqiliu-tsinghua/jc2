module

public import J2.FourteenC.Approx

/-! # Bounds for the inhomogeneous terms and the low root coefficients -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {a b c d e t z : R}

theorem Values.map {S : Type*} [CommRing S] (φ : R →+* S) (h : Values w a t b d e c) :
    Values (w.map φ) (φ a) (φ t) (φ b) (φ d) (φ e) (φ c) := by
  obtain ⟨h₁,h₂,h₃,h₄,e₂,e₃,e₄,e₅⟩ := h
  constructor <;> simp only [coeff_map,response_map,h₁,h₂,h₃,h₄,e₂,e₃,e₄,e₅,weight,
    map_mul,map_add,map_pow,map_zero,map_ofNat]

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable [CharP (ResidueField O) 5]

namespace Approx
variable (h : Approx s r n a τ b d u c)
include h

theorem at_weight (hi : i ≤ n) :
    Values (s.w.map (proj r.π i)) (proj r.π i a) (proj r.π i τ) (proj r.π i b)
      (proj r.π i d) (proj r.π i u) (proj r.π i c) := by
  simpa only [shorten_map,shorten_apply] using h.values.map (shorten r.π hi)

theorem high : r.π^84 ∣ b ∧ r.π^84 ∣ d := by
  let φ := proj r.π 84
  have ht := h.at_weight (show 84 ≤ n by have := h.start;omega)
  have hh : φ c = 0 := vanish.mpr ((pow_dvd_pow r.π (by decide : 84 ≤ 105)).trans h.bottom)
  have ha := (residue_ne_zero_iff_isUnit _).mp (h.center.trans_ne one_ne_zero)
  have hu : IsUnit (4*φ a^2) := by
    have h₄ : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
    simpa only [map_ofNat,map_mul,map_pow] using (h₄.mul (ha.pow 2)).map φ
  have he := ht.k4
  rw [coeff_map,vanish.mpr (s.fourth_bound r (by decide)),hh,mul_zero,add_zero] at he
  have hd := hu.mul_right_eq_zero.mp he.symm
  have hf := ht.k3
  rw [coeff_map,vanish.mpr (s.third_level r (by decide)).dvd,hh,hd,mul_zero,mul_zero,
    add_zero,add_zero] at hf
  exact ⟨vanish.mp (hu.mul_right_eq_zero.mp hf.symm),vanish.mp hd⟩

theorem small : red (s.w.coeff 1) = 2 ∧ red (s.w.coeff 2) = 1 := by
  have ht := h.at_weight (show 70 ≤ n by have := h.start;omega)
  have h₁ := ht.k1
  have h₂ := ht.k2
  rw [coeff_map,vanish.mpr h.improve,mul_zero,add_zero,← map_ofNat (proj r.π 70),← map_mul] at h₁
  rw [coeff_map,vanish.mpr h.improve,vanish.mpr h.quad,vanish.mpr h.middle,mul_zero,
    mul_zero,add_zero,add_zero,add_zero,← map_pow] at h₂
  rw [cut_residue r.low (by decide) h₁,cut_residue r.low (by decide) h₂,map_mul,map_ofNat,
    map_pow,h.center,mul_one,one_pow]
  exact ⟨rfl,rfl⟩

theorem bounds : r.π^70 ∣ b₁ s.w ∧ r.π^70 ∣ b₀ s.w ∧ r.π^n ∣ b₂ s.w := by
  have ht := h.at_weight (show 70 ≤ n by have := h.start;omega)
  have h₂ := ht.r2
  have h₃ := ht.r3
  have h₅ := h.values.r5
  rw [response_map,vanish.mpr h.improve,mul_zero] at h₂
  rw [response_map,vanish.mpr h.improve,vanish.mpr h.quad,mul_zero,mul_zero,add_zero,mul_zero] at h₃
  rw [response_map] at h₅
  have h₀ : r.π^n ∣ 1520 := by
    apply (vanish.mp (r.vanish_five (h.stop.trans (by decide)))).trans
    exact ⟨304,by norm_num⟩
  have hd := (pow_dvd_pow r.π (show 70 ≤ n by have := h.start;omega)).trans h₀
  exact ⟨dvd_add (dvd_mul_of_dvd_right (vanish.mp h₂) _) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left hd _) _),dvd_add (dvd_mul_of_dvd_right (vanish.mp h₃) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _),dvd_sub
    (dvd_mul_of_dvd_right (vanish.mp h₅) _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₀ _) _)⟩

end Approx

end J2.FourteenC
