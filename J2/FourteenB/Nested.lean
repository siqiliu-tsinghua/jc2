module

public import J2.FourteenB.Centers

/-! # Recovering the full inner scale from the constant coefficient -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 2200}

variable {z : Zoom 0 P Q (5*s.u) U} {w : Zoom 0 A B z.d V}

structure Nested (z : Zoom 0 P Q (5*s.u) U) (w : Zoom 0 A B z.d V) : Prop where
  nine : P.natDegree = 9
  five : Q.natDegree = 5
  inner : A.natDegree = 4
  other : B.natDegree = 5
  center : A.coeff 3 = 0
  unit : red w.d ≠ 0
  pair : Inside z.d z.F A

namespace Nested
variable (h : Nested z w)
include h

theorem level : LogBlock.Level (w.ρ^8) z.d := by
  have hl := w.inner_level h.unit
  rw [h.inner,h.other] at hl
  exact hl

theorem digit (hi : i ≤ 4) :
    ∃ y : O, P.coeff (5+i) = (z.ρ*w.ρ)^(4-i)*y ∧ red y = red (w.F.coeff i) := by
  have he := h.level.dvd.trans (h.pair i hi)
  rw [w.first.coeff w.nz,h.inner,← same_cut,map_mul,map_pow] at he
  obtain ⟨y,hy,hr⟩ := cut_factor w.rz (by omega) he
  refine ⟨y,?_,hr⟩
  rw [z.first.coeff z.nz,h.nine,hy,show 9-(5+i)=4-i by omega,mul_pow,mul_assoc]

theorem lower (r : Gauge O 2200) : Bounds r P := by
  have hx := z.order_dvd
  rw [h.nine,h.five] at hx
  have hθ : r.π^169 ∣ z.ρ*w.ρ := r.inner hx (by decide) (by decide) (by decide) h.level
  have aux (i j : ℕ) (hi : i ≤ 4) (hj : j = 169*(4-i)) : r.π^j ∣ P.coeff (5+i) := by
    obtain ⟨y,hy,_⟩ := h.digit hi
    rw [hy,hj,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hθ _) _
  exact ⟨aux 2 338 (by decide) rfl,aux 1 507 (by decide) rfl,aux 0 676 (by decide) rfl⟩

theorem width [CharZero K] (hl : Orders r P) : LogBlock.Level (r.π^210) (z.ρ*w.ρ) := by
  obtain ⟨x,hx,hr⟩ := h.digit (by decide : 0 ≤ 4)
  obtain ⟨y,hy,ht⟩ := h.digit (by decide : 1 ≤ 4)
  have hθ : z.ρ*w.ρ ∣ r.π^210 := by
    apply power_dvd (by decide : 0 < 4)
    rw [← pow_mul]
    exact (dvd_mul_right _ x).trans (hx.symm.dvd.trans hl.fourth.rev)
  have h₁ : red (w.F.coeff 1) = 0 := by
    have he : (z.ρ*w.ρ)^3*r.π ∣ r.π^840 :=
      (mul_dvd_mul (pow_dvd_pow_of_dvd hθ _) (dvd_refl _)).trans
        (by rw [← pow_mul,← pow_succ];exact pow_dvd_pow _ (by decide))
    rw [← ht]
    exact cut_unit r.low ((mul_dvd_mul_iff_left (pow_ne_zero 3 (mul_ne_zero z.nz w.nz))).mp
      (he.trans (hl.third.dvd.trans hy.dvd)))
  have hu := constant_unit w.block h.unit h₁
  apply LogBlock.Level.root _ (by decide : 0 < 4)
  rw [← pow_mul]
  exact hl.fourth.trans (LogBlock.Level.of_unit (hr.trans_ne hu) hx).symm

variable [CharZero K] [CharP (ResidueField O) 5]

/-- Cancel the original source from the thirteenth power. The remaining
five powers are enough to discard every translation error. -/
theorem depth (hl : Orders r P) : r.π^106 ∣ w.ρ := by
  have hm : z.ρ^13*w.ρ^8 ∣ r.π^2200 := by
    have he := z.source
    rw [h.nine,h.five] at he
    rw [r.step]
    exact (mul_dvd_mul (dvd_refl _) h.level.dvd).trans
      (he.symm.dvd.trans (LogBlock.Level.of_unit s.unit rfl).rev)
  have ht : r.π^2730 ∣ (z.ρ*w.ρ)^13 := by
    rw [show 2730 = 210*13 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd (h.width hl).dvd _
  apply power_dvd (by decide : 0 < 5)
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2200 r.nz)).mp
  rw [← pow_mul,← pow_add]
  rw [mul_pow,show 13 = 8+5 by decide,pow_add w.ρ,← mul_assoc] at ht
  exact ht.trans (mul_dvd_mul hm (dvd_refl _))

theorem transfer (hl : Orders r P) (hi : i ≤ 4) :
    proj r.π 841 (z.ρ^(4-i)*A.coeff i) = proj r.π 841 (P.coeff (5+i)) := by
  have hd : r.π^841 ∣ z.d := (pow_dvd_pow _ (by decide : 841 ≤ 106*8)).trans
    (by rw [pow_mul];exact (pow_dvd_pow_of_dvd (h.depth hl) 8).trans h.level.dvd)
  rw [z.first.coeff z.nz,h.nine,show 9-(5+i)=4-i by omega,map_mul,map_mul,
    same_cut.mpr (hd.trans (h.pair i hi))]

theorem impossible (hl : Orders r P) : False := by
  have hu := hl.second.congr (by decide : 440 < 841) (h.transfer hl (by decide : 2 ≤ 4))
  have hv := hl.third.congr (by decide : 840 < 841) (h.transfer hl (by decide : 1 ≤ 4))
  apply two_scales w h.inner h.other h.center h.unit (by decide : 0 < 20) (by decide)
    (h.width hl) ((pow_dvd_pow _ (by decide : 21 ≤ 106)).trans (h.depth hl)) hu
  exact (pow_dvd_pow _ (by decide : 210*3+(20+1) ≤ 840)).trans hv.dvd

end Nested

end J2.FourteenB
