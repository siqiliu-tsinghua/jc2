module

public import J2.FourteenB.Terms
public import J2.Fourteen.Projective

/-! # A common integral scale and bounds for the two negative responses -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}

variable {W : O[X]} {X Y Z H : O}

/-- A weighted integral representative, with at least one unit. -/
structure Scaled (r : Gauge O 2200) (W : O[X]) (X Y Z H : O) : Prop where
  band : Band W (r.π^400*X) (r.π^600*Y) (r.π^800*Z) H
  active : red X ≠ 0 ∨ red Y ≠ 0 ∨ red Z ≠ 0 ∨ red H ≠ 0

theorem scaled [IsAlgClosed K] (r : Gauge O 2200) (ht : Test (W.map O.subtype)) :
    ∃ X Y Z H, Scaled r W X Y Z H := by
  obtain ⟨X,Y,Z,H,h,_,hr⟩ := ht.project (pow_ne_zero 400 r.nz) (pow_ne_zero 600 r.nz)
    (pow_ne_zero 800 r.nz) one_ne_zero
  rw [one_mul] at h
  exact ⟨X,Y,Z,H,h,hr⟩

theorem deep_five {i : ℕ} (r : Gauge O 2200) (hi : i ≤ 2200) (hd : 5 ∣ x) : r.π^i ∣ x :=
  (pow_dvd_pow _ hi).trans (by rw [r.step];exact hd)

theorem very_high (W : O[X]) :
    5 ∣ a₂ W ∧ 5 ∣ 1520*W.coeff 4*(W^7).coeff 20 := by
  exact ⟨⟨7*(261*W.coeff 5-13*W.coeff 1*W.coeff 4),by unfold a₂;ring⟩,
    ⟨304*W.coeff 4*(W^7).coeff 20,by ring⟩⟩

namespace Scaled
variable (h : Scaled r W X Y Z H)
include h

theorem square : red X*red Z = red Y^2 := by
  have hh := h.band.square
  rw [mul_mul_mul_comm,← pow_add,mul_pow,← pow_mul] at hh
  rw [← map_mul,← map_pow,mul_left_cancel₀ (pow_ne_zero (400+800) r.nz) hh]

variable [CharP (ResidueField O) 5]

theorem minus (h₄ : r.π^440 ∣ W.coeff 4) : r.π^840 ∣ response W 4*H := by
  have hu : IsUnit (19:O) := by simpa using number_unit O (n:=19) (by decide)
  apply hu.dvd_mul_left.mp
  rw [← mul_assoc,eq_neg_of_add_eq_zero_right h.band.minus,dvd_neg,
    show 840 = 440+400 by decide,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h₄ _) (dvd_mul_right ..)

theorem last (h₄ : r.π^440 ∣ W.coeff 4) : r.π^1040 ∣ response W 5*H := by
  have hu : IsUnit (228:O) := by simpa using number_unit O (n:=228) (by decide)
  have hv : r.π^1040 ∣ 6384*W.coeff 4*(r.π^600*Y) := by
    rw [show 1040 = 440+600 by decide,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right h₄ _) (dvd_mul_right ..)
  have hb : r.π^1040 ∣ b₂ W*H := by
    rw [eq_neg_of_add_eq_zero_right h.band.last,dvd_neg]
    exact dvd_add hv (dvd_mul_of_dvd_left (deep_five _ (by decide) (very_high W).1) _)
  apply hu.dvd_mul_left.mp
  rw [← mul_assoc,show 228*response W 5*H =
      b₂ W*H+(1520*W.coeff 4*(W^7).coeff 20)*H by unfold b₂;ring]
  exact dvd_add hb (dvd_mul_of_dvd_left (deep_five _ (by decide) (very_high W).2) _)

theorem corrections (h₄ : r.π^440 ∣ W.coeff 4) :
    proj r.π 840 (b₁ W*H) = proj r.π 840 (114*(plus W*H)) ∧
    proj r.π 840 (b₀ W*H) = proj r.π 840 (228*(central W*H)) := by
  let φ := proj r.π 840
  have h₁ := vanish.mpr (h.minus h₄)
  have h₂ := vanish.mpr ((pow_dvd_pow _ (by decide : 840 ≤ 1040)).trans (h.last h₄))
  have hh : φ 1520 = 0 := vanish.mpr
    (deep_five r (by decide) ⟨304,by norm_num⟩)
  rw [map_mul] at h₁ h₂
  constructor
  · simp only [b₁,plus,map_add,map_mul,show proj r.π 840 1520 = 0 from hh]
    linear_combination -proj r.π 840 114*(proj r.π 840 2*h₁+proj r.π 840 3*h₂)
  · simp only [b₀,central,map_add,map_mul,show proj r.π 840 1520 = 0 from hh]
    linear_combination -proj r.π 840 228*(proj r.π 840 2*h₁+h₂)

end Scaled

end J2.FourteenB
