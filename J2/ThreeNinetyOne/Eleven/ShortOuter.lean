module

public import J2.ThreeNinetyOne.Eleven.ShortSupport

/-! # A divisibility estimate for the radial derivative of the outer factor -/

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

theorem Cong7.down (hs : Cong7 O a b) (h₇ : v⁻¹*7 ∈ O) (hb : v⁻¹*b ∈ O) :
    v⁻¹*a ∈ O := by
  obtain ⟨s,ht,he⟩ := hs.err
  rw [he,mul_add,← mul_assoc v⁻¹]
  exact add_mem hb (mul_mem h₇ ht)

namespace CoeffBound

theorem inner (hv : Red O v 0) (hn : v ≠ 0) (hw : RedPoly O (Good.dilate v⁻¹ w) W) :
    CoeffBound O v offSeven w := by
  constructor
  · intro i _
    rw [Stretch.root hn w i]
    exact mul_mem (hv.pow i).mem (hw.coeff _).mem
  intro i _ hi
  have hj : 0 < i := by unfold offSeven at hi; omega
  rw [Stretch.root hn w i,← mul_assoc,show v⁻¹*v^i = v^(i-1) by
    rw [show v^i=v*v^(i-1) by rw [← pow_succ',Nat.sub_add_cancel hj],← mul_assoc,
      inv_mul_cancel₀ hn,one_mul]]
  exact mul_mem (hv.pow _).mem (hw.coeff _).mem

theorem linear (hv : Red O v 0) (hn : v ≠ 0) (hb : Red O β 1) :
    CoeffBound O v offSeven (L (v*β)) := by
  apply inner hv hn
  rw [Good.linear,map_add,map_one,map_mul,dilate_C,dilate_X,← mul_assoc,← map_mul,
    mul_right_comm v β v⁻¹,mul_inv_cancel₀ hn,one_mul]
  exact (RedPoly.one O).add (hb.const.mul (RedPoly.var O))

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
include pr sol

theorem outer : CoeffBound O v offSeven l := by
  have ht := pr.stage.roots
  have hh := sol.root pr.stage.split ht.l0 ht.left
  refine ⟨fun i hi => (hh i hi).left,?_⟩
  intro i hi hx
  apply (hh i hi).down (by simpa using (pr.seven (by decide : 1 < 21)).mem)
  rw [(Correction.off hx).1,mul_zero]
  exact O.zero_mem

theorem translated (hs : v⁻¹*(7⁻¹*l.coeff 1) ∈ O) (hi : i < 49) (hx : afterSeven i) :
    v⁻¹*(7⁻¹*l.coeff i) ∈ O := by
  unfold afterSeven at hx
  have ht := pr.stage.roots
  have hh := sol.root pr.stage.split ht.l0 ht.left
  have h₇ : v⁻¹*7 ∈ O := by simpa using (pr.seven (by decide : 1 < 21)).mem
  by_cases h₁ : i = 1
  · rwa [h₁]
  by_cases h₈ : i = 8
  · rw [h₈]
    exact (Correction.copied hh ht.left pr.stage.split.degree (by decide : 0 < 1)
      (by decide)).down h₇ hs
  have hr := Correction.off_row hh ht.left (by omega : ¬ 7 ∣ i) hi
  have hd := pr.stage.split.degree
  apply hr.down h₇
  rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < i),back,
    ite_eq_left (by omega : 7 ≤ i),coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < i-7)]
  simp

theorem radial (hs : v⁻¹*(7⁻¹*l.coeff 1) ∈ O) :
    CoeffBound O v afterSeven (C (7:K)⁻¹*GD.radial l) := by
  have ht := pr.stage.roots
  have hh := sol.root pr.stage.split ht.l0 ht.left
  constructor
  · intro i hi
    rw [coeff_C_mul,radial_coeff]
    by_cases hx : 7 ∣ i
    · obtain ⟨j,rfl⟩ := hx
      push_cast
      rw [mul_assoc,← mul_assoc (7:K)⁻¹,inv_mul_cancel₀ (by norm_num : (7:K) ≠ 0),one_mul]
      exact mul_mem (Red.nat O _).mem (hh _ hi).left
    have hu := (hh i hi).elim
    rw [(Correction.off hx).1,sub_zero] at hu
    rw [mul_left_comm]
    exact mul_mem (Red.nat O _).mem hu
  intro i hi hx
  rw [coeff_C_mul,radial_coeff,mul_left_comm (7:K)⁻¹,mul_left_comm v⁻¹]
  exact mul_mem (Red.nat O _).mem (translated pr sol hs hi hx)

end CoeffBound

end Short

end J2.ThreeNinetyOne.Eleven
