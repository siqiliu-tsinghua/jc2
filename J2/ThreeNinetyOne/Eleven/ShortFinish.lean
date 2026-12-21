module

public import J2.ThreeNinetyOne.Eleven.ShortUpper

/-! # Elimination of the sevenfold reduction using the third response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Fine

theorem middle_zero [CharP K 7] {x : ℕ → K} (hr : ∀ i < 4, form x i = 0)
    (h₅ : form x 5 = 0) : form x 6 = 0 := by
  have h₁ := hr 1 (by decide)
  have h₂ := hr 2 (by decide)
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  norm_num [form,coord,table,Finset.sum_range_succ] at h₁ h₂ h₅
  rw [show form x 6 = 2*x 6 by norm_num [form,coord,table,Finset.sum_range_succ]]
  linear_combination h₁-h₂-h₅+(x 0+x 1+x 3+x 6)*h₇

theorem first_zero [CharP K 7] {x : ℕ → K} (hr : ∀ i < 4, form x i = 0)
    (h₅ : form x 5 = 0) (h₇ : form x 7 = 0) : x 0 = 0 := by
  have h₀ := hr 0 (by decide)
  have h₁ := hr 1 (by decide)
  have h₃ := hr 3 (by decide)
  have ht : (7:K) = 0 := CharP.cast_eq_zero _ 7
  norm_num [form,coord,table,Finset.sum_range_succ] at h₀ h₁ h₃ h₅ h₇
  linear_combination 2*h₀+h₁+3*h₃+3*h₅-h₇-
    (3*x 0+3*x 1+3*x 2+3*x 3+2*x 4+x 5+2*x 6)*ht

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)

include pr sol in
theorem Observed.final (obs : Observed O v z h 7⁻¹ x)
    (hc : Sixth.Columns O h v) : x 0 = 0 := by
  have hr : ∀ i < 4, form x i = 0 := fun _ hi => obs.first pr sol hi
  have ht (i) (hi : i < 3) :
      low3 h.coeff 1 v z (3+i) = e * high3 h.coeff i * (31*32*33) := by
    exact (div_eq_iff (by norm_num : (31:K)*32*33 ≠ 0)).mp
      (sub_eq_zero.mp (pr.stage.source.sys.three i (by omega)))
  let a := (v⁻¹^4*e)*(2*(31*32*33))
  have hm := obs.third 1 (by decide)
  rw [ht 1 (by decide)] at hm
  have ha : Red O a (form x 6 / 5) :=
    hm.divide hc.middle (char_ne 5 (by decide)) _ (by dsimp [a]; ring)
  have h₅ : form x 5 = 0 := by
    obtain ⟨Y,hY⟩ := Red.exists_of_mem hc.lower
    have hu := obs.third 0 (by decide)
    rw [ht 0 (by decide)] at hu
    have hv := pr.nz
    simpa using hu.eq (ha.mul (pr.stage.vel.mul hY)) (by dsimp [a]; field_simp)
  rw [middle_zero hr h₅,zero_div] at ha
  apply first_zero hr h₅
  obtain ⟨Y,hY⟩ := Red.exists_of_mem hc.upper
  have hu := obs.third 2 (by decide)
  rw [ht 2 (by decide)] at hu
  simpa using hu.eq (ha.mul hY) (by dsimp [a]; ring)

end Fine

theorem Profile.impossible [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (pr : Profile O f g h r t l w v z c e W) : False := by
  obtain ⟨β,hb,hw⟩ := pr.direction
  have sol := pr.solid
  obtain ⟨x,hx,s,obs⟩ := Fine.refined pr sol hb
  exact one_ne_zero (hx.symm.trans (obs.final pr sol (Sixth.columns pr sol hb s hw)))

end Short

end J2.ThreeNinetyOne.Eleven
