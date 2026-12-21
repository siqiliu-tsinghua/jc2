module

public import J2.ThreeNinetyOne.Eleven.ThirteenTwinRules

/-! # The second inverse multiplier and the squared half-difference -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
namespace Twin

theorem center : diff entry (1:ℤ) 0 0 0 % 7 = 1 ∧ slope entry 1 0 % 7 = 2 := by
  decide +kernel

variable [CharP (ResidueField O) 7]

theorem units (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (hv : Red O v 1) (hz : Red O z 0) (hb : Red O b 0) :
    Red O (diff h.coeff v z b 0) 1 ∧ Red O (slope h.coeff v 0) 2 := by
  have hu := diff_rule (cast_rules (ResidueField O)) (castEntry _)
    (v:=1) (z:=0) (b:=0) (V:=1) (Z:=0) (B:=0) (by simp) (by simp) (by simp) (by decide : 0 < 2)
  have hs := slope_rule (cast_rules (ResidueField O)) (castEntry _)
    (v:=1) (V:=1) (by simp) (by decide : 0 < 2)
  have hr := diff_rule (residue_rules O) hh hv hz hb (by decide : 0 < 2)
  have ht := slope_rule (residue_rules O) hh hv (by decide : 0 < 2)
  rw [← hu,CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat,center.1,Int.cast_one] at hr
  rw [← hs,CharP.intCast_eq_intCast_mod _ 7,Nat.cast_ofNat,center.2,Int.cast_ofNat] at ht
  exact ⟨hr,ht⟩

variable [CharZero K]

theorem factor (y : Simultaneous h v z c e)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (hv : Red O v 1) (hz : Red O z 0) (he : e ∉ O) :
    Red O (z*e⁻¹/7) 4 := by
  have hn : e ≠ 0 := fun he' => he (he'.symm ▸ O.zero_mem)
  obtain ⟨hd,hs⟩ := units hh hv hz (Red.reciprocal he)
  apply hd.solve hs (char_ne 2 (by decide))
  · have hr := extract y hn (by decide : 0 < 2)
    linear_combination hr/7
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  linear_combination h₇

end Twin

variable [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]

theorem Setup.resonance (y : Setup O f g h u v z c e U V Z) :
    Twin.cross h.coeff (v/u) (z/u^2) e⁻¹ = 0 ∧
      Red O (z/u^2*e⁻¹/7) 4 ∧ z ≠ 0 := by
  have he := y.both_poles.2
  have hv : Red O (v/u) 1 := by
    simpa only [sub_add_cancel,zero_add] using y.base.rw₀.add (Red.one O)
  have hr := Twin.factor y.sys y.root hv y.base.rz he
  refine ⟨Twin.relation y.sys (fun hz => he (hz.symm ▸ O.zero_mem)),hr,fun hz => ?_⟩
  exact hr.ne (char_ne 4 (by decide)) (by rw [hz,zero_div,zero_mul,zero_div])

end Thirteen

end J2.ThreeNinetyOne.Eleven
