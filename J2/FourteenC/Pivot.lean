module

public import J2.FourteenC.Rows
public import J2.FourteenC.Square

/-! # Leading order of the first negative row in the third family -/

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

theorem weight_unit (ha : red a = 1) (ht : red τ = 0 ∨ red τ = 3) :
    red (weight a τ) ≠ 0 := by
  simp only [weight,map_add,map_mul,map_pow,map_ofNat,ha,one_pow]
  rcases ht with ht|ht <;> rw [ht] <;> intro he <;> apply one_ne_zero (α:=E)
  · linear_combination -he+five E
  · linear_combination 2*he-23*five E

omit [CharP (ResidueField O) 5] in
theorem ratio_exists (hl : LogBlock.Level (r.π^i) x)
    (hd : r.π^(i+1) ∣ y) : ∃ b, red b = 0 ∧ x*b = 343*y := by
  have he : x*r.π ∣ 343*y := dvd_mul_of_dvd_right
    ((mul_dvd_mul hl.rev (dvd_refl r.π)).trans (by rw [← pow_succ];exact hd)) _
  obtain ⟨z,hz⟩ := he
  exact ⟨r.π*z,by rw [map_mul,r.low,zero_mul],by rw [← mul_assoc,← hz]⟩

omit [CharP (ResidueField O) 5] in
theorem ratio_bound (hl : LogBlock.Level (r.π^i) x) (he : x*b = 343*y)
    (hd : r.π^(i+j) ∣ y) : r.π^j ∣ b := by
  apply (mul_dvd_mul_iff_left (hl.nz (pow_ne_zero i r.nz))).mp
  rw [he]
  exact dvd_mul_of_dvd_right ((mul_dvd_mul hl.rev (dvd_refl _)).trans
    (by rw [← pow_add];exact hd)) _

namespace Approx
variable (h : Approx s r (i+1) a τ b d u c)
include h

theorem pivot (ht : red τ = 0 ∨ red τ = 3) (hd : LogBlock.Level (r.π^i) d) :
    LogBlock.Level (r.π^i) (19*response s.w 4) := by
  obtain ⟨D,hD,hr⟩ := hd.factor (pow_ne_zero _ r.nz)
  have h₄ : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
  have h₅ : IsUnit (19:O) := by simpa using number_unit O (n:=19) (by decide)
  apply r.lift (y:=19*(4*a*weight a τ*D)) (by omega : i < i+1)
  · rw [map_mul,← response_map,h.values.r4,hD]
    simp only [weight,map_add,map_mul,map_ofNat,map_pow]
    ring
  · simp only [map_mul]
    exact mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr h₅) (mul_ne_zero
      (mul_ne_zero (mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr h₄)
        (h.center.trans_ne one_ne_zero)) (weight_unit h.center ht)) hr)

theorem project (ht : red τ = 0 ∨ red τ = 3) (hd : LogBlock.Level (r.π^i) d) :
    5 ∣ s.w.coeff 4 ∧ ∃ y B D H : O, IsUnit y ∧
      r.π^71 ∣ B ∧ r.π^71 ∣ D ∧ Adjusted s.w y B D H := by
  have hl := h.pivot ht hd
  have hn := h.stop
  have hw := s.fourth_bound r (by decide : 84*5 ≤ 420)
  have div {x : O} (hx : r.π^70 ∣ x) : r.π^(i+1) ∣ s.w.coeff 4*x :=
    (pow_dvd_pow _ (by omega : i+1 ≤ 84+70)).trans (by rw [pow_add];exact mul_dvd_mul hw hx)
  obtain ⟨hb,hd',hc⟩ := h.bounds
  obtain ⟨B,hB,eB⟩ := ratio_exists hl (div hb)
  obtain ⟨D,_,eD⟩ := ratio_exists hl (div hd')
  obtain ⟨H,hH,eH⟩ := ratio_exists hl hc
  have he : Corrections s.w B D H := ⟨by rw [eB,mul_assoc],by rw [eD,mul_assoc],eH⟩
  have hp : IsUnit (s.w.coeff 1^2-3*s.w.coeff 2) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_pow,map_mul,map_ofNat red (n:=3),h.small.1,h.small.2]
    norm_num
  obtain ⟨y,hy⟩ := adjust s.test he (right_ne_zero_of_mul (hl.nz (pow_ne_zero i r.nz))) hp
  have hu := hy.unit h.small.1 h.small.2 hB
  have h₄ := hy.drop hu hH
  have hq : r.π^(i+71) ∣ s.w.coeff 4 :=
    (pow_dvd_pow _ (by omega : i+71 ≤ 420)).trans (by rw [r.step];exact h₄)
  exact ⟨h₄,y,B,D,H,hu,ratio_bound hl eB (dvd_mul_of_dvd_left hq _),
    ratio_bound hl eD (dvd_mul_of_dvd_left hq _),hy⟩

end Approx

end J2.FourteenC
