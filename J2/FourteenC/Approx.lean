module

public import J2.FourteenC.Initial
public import J2.Fourteen.Levels

/-! # Improving the linear coefficient and reading the common table -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

local notation "ψ" => proj r.π n

/-- The cubic and the origin factor may come from distinct scales. -/
structure Approx (s : Setup O) (r : Gauge O 420) (n : ℕ) (a τ b d u c : O) : Prop where
  start : 85 ≤ n
  stop : n ≤ 121
  center : red a = 1
  linear : r.π^35 ∣ b
  quad : r.π^70 ∣ d
  middle : r.π^70 ∣ u
  bottom : r.π^105 ∣ c
  form : s.f.map (proj r.π n) = model (proj r.π n a) (proj r.π n τ) (proj r.π n b)
    (proj r.π n d) (proj r.π n u) (proj r.π n c)

namespace Approx
variable (h : Approx s r n a τ b d u c)
local notation "φ" => proj r.π 70
include h

theorem early : s.f.map φ = model (φ a) (φ τ) (φ b) 0 0 0 := by
  have he := congrArg (Polynomial.map (shorten r.π (show 70 ≤ n by have := h.start;omega))) h.form
  rw [shorten_map] at he
  simp only [model,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
    map_X,map_C,shorten_apply,vanish.mpr h.quad,vanish.mpr h.middle,
    vanish.mpr ((pow_dvd_pow r.π (by decide : 70 ≤ 105)).trans h.bottom)] at he
  exact he

variable [CharP (ResidueField O) 5]

theorem improve : r.π^70 ∣ b := by
  let := r.char (by decide : 0 < 70) (by decide)
  have hh : φ b^2 = 0 := by
    rw [← map_pow,vanish,show 70 = 35*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd h.linear _
  have he := initial (s.stem.map φ) h.early hh
  rw [coeff_map,vanish.mpr ((pow_dvd_pow r.π (by decide : 70 ≤ 84)).trans
    (s.third_level r (by decide : 84*5 = 420)).dvd)] at he
  have ha := (residue_ne_zero_iff_isUnit a).mp (h.center.trans_ne one_ne_zero)
  have hu : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
  have hv : IsUnit (4*φ a^2) := by
    simpa only [map_mul,map_pow,map_ofNat] using (hu.mul (ha.pow 2)).map φ
  exact vanish.mp (hv.mul_right_eq_zero.mp he.symm)

theorem values : Values (s.w.map ψ) (ψ a) (ψ τ) (ψ b) (ψ d) (ψ u) (ψ c) := by
  have hi := h.start
  have hj := h.stop
  let := r.char (by omega : 0 < n) (by omega)
  obtain ⟨B,hB⟩ := h.improve
  obtain ⟨D,hD⟩ := h.quad
  obtain ⟨U,hU⟩ := h.middle
  obtain ⟨V,hV⟩ := h.bottom
  have he := h.form
  simp only [hB,hD,hU,hV,map_mul,map_pow] at he ⊢
  exact FourteenC.values (r.zero h.stop) (s.stem.map ψ) he

end Approx

end J2.FourteenC
