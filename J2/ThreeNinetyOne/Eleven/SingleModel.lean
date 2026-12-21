module

public import J2.ThreeNinetyOne.Eleven.SingleThird

/-! # The two shapes with a simple residual factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
local notation "L" => Good.linear

def slope (plain : Bool) : ℕ := if plain then 1 else 3

def block (plain : Bool) (i : ℕ) := DoubleMinus.binom 14 i*slope plain^i

def sample (plain : Bool) (i : ℕ) : ℤ :=
  ((block plain i+(if i = 0 then 0 else block plain (i-1))) % 7 : ℕ)

def model (K : Type*) [Field K] (plain : Bool) (i : ℕ) : K := sample plain i

theorem start (K : Type*) [Field K] (plain : Bool) : Head (model K plain) := by
  have hr (i : ℕ) (v : ℤ) (he : sample plain i = v) : model K plain i = v := by
    rw [model,he]
  constructor
  · simpa using hr 0 1 (by cases plain <;> rfl)
  · simpa using hr 1 1 (by cases plain <;> rfl)
  · simpa using hr 2 0 (by cases plain <;> rfl)
  · simpa using hr 3 0 (by cases plain <;> rfl)
  · simpa using hr 4 0 (by cases plain <;> rfl)
  simpa using hr 5 0 (by cases plain <;> rfl)

set_option maxHeartbeats 1500000 in
theorem readings (plain : Bool) :
    high2 (sample plain) 1 % 7 = 0 ∧
    high3 (sample plain) 0 % 7 = (if plain then 2 else 1) ∧
    high3 (sample plain) 1 % 7 = 0 := by
  cases plain <;> decide +kernel

variable [CharP K 7]

theorem ends (K : Type*) [Field K] [CharP K 7] (plain : Bool) :
    high2 (model K plain) 1 = 0 ∧
    high3 (model K plain) 0 = (if plain then 2 else 1) ∧
    high3 (model K plain) 1 = 0 := by
  have hr : Match (fun i : ℤ => fun x : K => (i:K) = x) 49 (sample plain) (model K plain) :=
    fun _ _ => rfl
  have T := cast_rules K
  have h₂ := T.far2 hr
  have h₃ := T.far3 hr
  obtain ⟨ha,hb,hc⟩ := readings plain
  refine ⟨?_,?_,?_⟩
  · rw [← h₂ 1 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,ha,Int.cast_zero]
  · rw [← h₃ 0 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,hb]
    split <;> simp
  rw [← h₃ 1 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,hc,Int.cast_zero]

theorem far_ne (K : Type*) [Field K] [CharP K 7] (plain : Bool) :
    high3 (model K plain) 0 ≠ 0 := by
  rw [(ends K plain).2.1]
  split
  · exact char_ne 2 (by decide)
  exact one_ne_zero

theorem model_eq (plain : Bool) (i : ℕ) :
    (L (slope plain:K)^14*L 1).coeff i = model K plain i := by
  rw [model,sample,Int.cast_natCast,← CharP.natCast_eq_natCast_mod K 7]
  have he : L (1:K) = 1+X := by simp [Good.linear]
  rw [he,mul_add,mul_one,coeff_add]
  cases i with
  | zero => simp [block,DoubleMinus.binom_eq,lin_coeff]
  | succ i => simp [block,DoubleMinus.binom_eq,lin_coeff,coeff_mul_X]

omit [CharP K 7] in
theorem scale_linear (a b : K) : Good.dilate b (L a) = L (a*b) := by
  rw [linear,linear,map_add,map_one,map_mul,dilate_X,dilate_C,← mul_assoc,← map_mul]

section

variable [CharP (ResidueField O) 7] {plain : Bool}

omit [CharP K 7] in
theorem root_shape (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^7*L B^4) : Agree 49 H (L 1^14*L B) := by
  have hh := (x.root.coeff 0).eq (Red.one O) x.unit
  have ha := ((x.root.pow 4).agree x.small x.fourth).symm
  have ht : Agree 49 (F^37) H := by
    apply (ha.pow 37).trans
    rw [show (H^4)^37 = H*(H^3)^49 by ring]
    simpa only [mul_one] using (Agree.refl H).mul (high_unit (unit_origin_pow hh 3))
  apply ht.symm.trans
  rw [hf,mul_pow,← pow_mul,← pow_mul,show 7*37 = 14+49*5 from rfl,
    show 4*37 = 1+49*3 from rfl,pow_add,pow_add,pow_mul,pow_mul,pow_one]
  exact Agree.mul (by simpa only [one_pow,mul_one] using
    (Agree.refl (L 1^14)).mul ((high_unit (linear_zero 1)).pow 5))
    (by simpa only [one_pow,mul_one] using
      (Agree.refl (L B)).mul ((high_unit (linear_zero B)).pow 3))

omit [CharP K 7] in
theorem normalize (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^7*L B^4) (hi : B*(slope plain : ResidueField O) = 1) :
    ∃ f' g' h' v' z' F' G' H' V' Z',
      Lifted O f' g' h' u v' z' F' G' H' U V' Z' ∧ h'.coeff 1 = 1 ∧
      Match (Red O) 49 h'.coeff (model (ResidueField O) plain) := by
  have hb : B ≠ 0 := left_ne_zero_of_mul_eq_one hi
  have hr := root_shape x hf
  have he : H.coeff 1 = B := by
    have hp : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    rw [hr.coeff (by decide : 1 < 49),mul_coeff_one,lin_coeff,lin_coeff,linear_zero]
    norm_num [linear,Nat.choose,coeff_one]
    linear_combination 2*hp
  have hh := x.root.coeff 1
  rw [he] at hh
  have hd := hh.inv hb
  have hs : B⁻¹ = (slope plain:ResidueField O) := (inv_eq_of_mul_eq_one_right hi)
  have hx := x.scale hd (inv_ne_zero hb)
  refine ⟨_,_,_,_,_,_,_,_,_,_,hx,?_,?_⟩
  · rw [coeff_dilate,pow_one,mul_inv_cancel₀ (hh.ne hb)]
  have hg := agree_dilate hr B⁻¹
  rw [map_mul,map_pow,scale_linear,scale_linear,one_mul,mul_inv_cancel₀ hb] at hg
  intro i h'
  have hr' := hx.root.coeff i
  rw [hg.coeff h',hs,model_eq] at hr'
  exact hr'

end

end Single

end J2.ThreeNinetyOne.Eleven
