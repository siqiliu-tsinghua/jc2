module

public import J2.FourteenC.Pivot

/-! # The two contradictions supplied by a cubic model of the indicated precision -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable [CharP (ResidueField O) 5]

namespace Approx

theorem zero (h : Approx s r 85 a τ b d u c) (ht : red τ = 0)
    (hf : ExactFourth (s.f.map red)) : False := by
  have hl := s.fourth_level r (by decide : 84*5 = 420) hf
  obtain ⟨D,hD⟩ := h.high.2
  have he := h.values.k4
  let φ := proj r.π 85
  have hc : φ c = 0 := vanish.mpr ((pow_dvd_pow r.π (by decide : 85 ≤ 105)).trans h.bottom)
  rw [coeff_map,hc,mul_zero,add_zero,hD] at he
  obtain ⟨z,hz,hr⟩ := cut_factor r.low (by decide : 84 < 85)
    (b:=s.w.coeff 4) (c:=4*a^2*D) (by
      rw [he]
      simp only [map_mul,map_ofNat,map_pow]
      ring)
  have hu : red D ≠ 0 := by
    have hx : LogBlock.Level (r.π^84) (r.π^84*z) := hz ▸ hl
    have hn := hx.read (pow_ne_zero 84 r.nz)
    rw [hr,map_mul] at hn
    exact right_ne_zero_of_mul hn
  have hh := (h.project (.inl ht) (LogBlock.Level.of_unit hu hD)).1
  have hd : r.π^85 ∣ r.π^84 := (pow_dvd_pow _ (by decide : 85 ≤ 420)).trans
    (by rw [r.step];exact hh.trans hl.rev)
  have hh' : red (1:O) = 0 := r.deep (by decide : 84 < 85) (by rw [mul_one];exact hd)
  simp at hh'

theorem three (h : Approx s r 121 a τ b d u c) (ht : red τ = 3)
    (hd : LogBlock.Level (r.π^120) d) : r.π^71 ∣ u ∧ r.π^106 ∣ c := by
  obtain ⟨hh,y,B,D,H,hy,hB,hD,he⟩ := h.project (.inr ht) hd
  have h₄ : r.π^420 ∣ s.w.coeff 4 := by rw [r.step];exact hh
  have ha := (residue_ne_zero_iff_isUnit a).mp (h.center.trans_ne one_ne_zero)
  constructor
  · let φ := proj r.π 71
    let := r.char (by decide : 0 < 71) (by decide)
    have h₁ := h.at_weight (by decide : 71 ≤ 121)
    have hb : φ b = 0 := vanish.mpr ((pow_dvd_pow r.π (by decide : 71 ≤ 84)).trans h.high.1)
    have hd' : φ d = 0 := vanish.mpr ((pow_dvd_pow r.π (by decide : 71 ≤ 120)).trans hd.dvd)
    have hk : (s.w.map φ).coeff 3 = 0 := by
      rw [coeff_map,vanish]
      exact (pow_dvd_pow r.π (by decide : 71 ≤ 84)).trans (s.third_level r (by decide)).dvd
    have ha' := (he.map φ).axis (a:=φ a) (hy.map φ)
      (by rw [h₁.k1,hb,mul_zero,add_zero]) hk (vanish.mpr hB) (vanish.mpr hD)
    rw [h₁.k2,hb,hd',mul_zero,mul_zero,add_zero,add_zero,
      add_eq_left] at ha'
    have hv : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
    have hv' : IsUnit (4:LogBlock.Cut r.π 71) := by simpa only [map_ofNat] using hv.map φ
    exact vanish.mp (hv'.mul_right_eq_zero.mp ha')
  let φ := proj r.π 106
  have hk := (h.at_weight (by decide : 106 ≤ 121)).k4
  rw [coeff_map,vanish.mpr ((pow_dvd_pow r.π (by decide : 106 ≤ 420)).trans h₄),
    vanish.mpr ((pow_dvd_pow r.π (by decide : 106 ≤ 120)).trans hd.dvd),mul_zero,zero_add] at hk
  exact vanish.mp ((ha.map φ).mul_right_eq_zero.mp hk.symm)

end Approx

end J2.FourteenC
