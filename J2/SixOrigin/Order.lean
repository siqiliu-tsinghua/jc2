module

public import J2.SixMark.Low
public import J2.LogBlock.Outer
public import J2.LogBlock.Digit

/-! # The two low coefficients at the first scale of the six roots -/

@[expose] public section
noncomputable section
namespace J2.SixOrigin
open Polynomial IsLocalRing Good LogBlock Fourteen SixMark

open GD

section
variable {R : Type*} [CommRing R] [CharP R 5] {f g w : R[X]} {t : R}

theorem small_power (hf : f.coeff 0 = 1) : Agree 5 (f^5) 1 := by
  have hh : X ∣ f-1 := X_dvd_iff.mpr (by rw [coeff_sub,hf,coeff_one_zero,sub_self])
  have hp := pow_dvd_pow_of_dvd hh 5
  rw [sub_pow_char,one_pow] at hp
  exact hp

theorem inverse_four (hs : Stem (f*(1+C t*X^5)) g w) : Agree 5 w (f^4) := by
  have ht : Agree 5 (f*(1+C t*X^5)) f := by
    rw [Agree,mul_add,mul_one,add_sub_cancel_left,← mul_assoc]
    exact dvd_mul_left ..
  have hr := (((small_power hs.unit).pow 3).mul (.refl w)).symm
  rw [one_pow,one_mul,← pow_mul,← pow_succ,show 5*3+1 = 4*4 by decide,pow_mul] at hr
  exact hr.trans (((hs.fourth.lower (by decide : 5 ≤ 25)).trans ht).pow 4)

end

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

def term (F : O[X]) (i : ℕ) := ((reflect 6 F)^4).coeff i

theorem initial (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U)
    [CharZero K] [CharP (ResidueField O) 5] (hi : i < 5) :
    5 ∣ s.w.coeff i - W.ρ^i*term W.F i := by
  let φ := proj (5:O) 1
  have hl : red (5:O) = 0 := by rw [map_ofNat,five]
  let := char5 hl (by decide : 0 < 1) (by rw [pow_one])
  have he := (inverse_four (h.view φ (vanish.mpr (by rw [pow_one])))).coeff hi
  rw [coeff_map,← Polynomial.map_pow,coeff_map,W.first.forward W.nz h.six,
    ← map_pow,stretch_coeff,mul_comm] at he
  simpa only [pow_one,term] using same_cut.mp he

variable [CharP (ResidueField O) 5]

theorem source (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U) :
    LogBlock.Level (W.ρ^20*W.d) 5 := by
  have he := W.source
  rw [h.six,s.Gdegree] at he
  change 5*s.u = W.ρ^20*W.d at he
  rw [← he]
  exact (LogBlock.Level.of_unit s.unit rfl).symm

variable [CharZero K]

theorem third (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U) :
    W.ρ^5*W.d ∣ term W.F 3^5 := by
  obtain ⟨_,d,_,he⟩ := s.stem.depth red s.mark
  have h₁ : 5 ∣ s.w.coeff 3^5 := ⟨d,he⟩
  have h₂ := (initial h W (by decide : 3 < 5)).trans
    (sub_dvd_pow_sub_pow (s.w.coeff 3) (W.ρ^3*term W.F 3) 5)
  have ht := (source h W).dvd.trans ((dvd_sub_right h₁).mp h₂)
  rw [mul_pow,← pow_mul,show 20 = 3*5+5 by decide,pow_add, mul_assoc] at ht
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ W.nz)).mp ht

theorem fourth [IsAlgClosed K] (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U)
    (hf : ExactFourth (s.f.map red)) : LogBlock.Level W.d (term W.F 4^5) := by
  obtain ⟨r⟩ := gauge (O:=O) (by decide : 0 < 20)
  have hh : LogBlock.Level (r.π^4) (W.ρ^4*term W.F 4) := by
    apply (s.fourth_level r (by decide : 4*5 = 20) hf).congr (by decide : 4 < 20)
    symm
    rw [same_cut,r.step]
    exact initial h W (by decide)
  have ht := hh.pow 5
  rw [← pow_mul,show 4*5 = 20 by decide,r.step,mul_pow,← pow_mul] at ht
  exact ((source h W).trans ht).cancel (pow_ne_zero _ W.nz)

end J2.SixOrigin
