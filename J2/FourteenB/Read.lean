module

public import J2.FourteenB.Input

/-! # Eleven coefficient readings for the second residue family -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {z a b c d u v l t : R}
    {i j k m n D : ℕ} {T : Sheet}

open Check.Filtered
variable [CharP R 5]

theorem View.initial3 (h : View low 400 338 507 676 441 w t b l u v c) :
    w.coeff 3 = u+4*l := by
  have he := h.equal (p:=low.k 3)
    (r:=second 338+Form.num 4*errorTerm 400) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_num,
    h.data.lEq,h.data.uEq,
    h.rows.k (by decide : 3 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_ofNat] using he

theorem View.initial4 (h : View low 400 338 507 676 441 w t b l u v c) :
    w.coeff 4 = 4*u := by
  have he := h.equal (p:=low.k 4)
    (r:=Form.num 4*second 338) (by decide +kernel)
  simp only [Form.run_mul,Form.run_num,
    h.data.uEq,
    h.rows.k (by decide : 4 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_mul,map_ofNat] using he

theorem View.unit1 (h : View common 440 440 507 676 841 w t b l u v c) :
    w.coeff 1 = 1+4*b := by
  have he := h.equal (p:=common.k 1)
    (r:=Form.num 1+Form.num 4*root) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_num,
    h.data.bEq,
    h.rows.k (by decide : 1 ≤ 5),
    Nat.cast_one,Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_one,map_ofNat] using he

theorem View.early2 (h : View common 440 440 507 676 201 w t b l u v c) :
    w.coeff 2 = 4*b := by
  have he := h.equal (p:=common.k 2)
    (r:=Form.num 4*root) (by decide +kernel)
  simp only [Form.run_mul,Form.run_num,
    h.data.bEq,
    h.rows.k (by decide : 2 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_mul,map_ofNat] using he

theorem View.positive (h : View common 440 440 507 676 601 w t b l u v c) :
    response w 2+2*response w 4+3*response w 5 = (2*t^2+4*t^3)*b^3 := by
  have he := h.equal (p:=common.r 2+Form.num 2*common.r 4+Form.num 3*common.r 5)
    (r:=(Form.num 2*tau.power 2+Form.num 4*tau.power 3)*root.power 3) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.tEq,h.data.bEq,
    h.rows.r (by decide : 2 ≤ 5),h.rows.r (by decide : 4 ≤ 5),h.rows.r (by decide : 5 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_ofNat] using he

theorem View.central (h : View common 440 440 507 676 801 w t b l u v c) :
    response w 3+2*response w 4+response w 5 = (4*t^2+3*t^3)*b^4 := by
  have he := h.equal (p:=common.r 3+Form.num 2*common.r 4+common.r 5)
    (r:=(Form.num 4*tau.power 2+Form.num 3*tau.power 3)*root.power 4) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.tEq,h.data.bEq,
    h.rows.r (by decide : 3 ≤ 5),h.rows.r (by decide : 4 ≤ 5),h.rows.r (by decide : 5 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_ofNat] using he

theorem View.merged4 (h : View common 440 440 507 676 841 w t b l u v c) :
    response w 4 = t^3*(4+2*b)*v := by
  have he := h.equal (p:=common.r 4)
    (r:=tau.power 3*(Form.num 4+Form.num 2*root)*third 507) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.tEq,h.data.bEq,h.data.vEq,
    h.rows.r (by decide : 4 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_ofNat] using he

theorem View.merged5 (h : View common 440 440 507 676 841 w t b l u v c) :
    response w 5 = t^3*((1+3*b)*v+2*c) := by
  have he := h.equal (p:=common.r 5)
    (r:=tau.power 3*((Form.num 1+Form.num 3*root)*third 507+Form.num 2*fourth 676)) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.tEq,h.data.bEq,h.data.vEq,h.data.cEq,
    h.rows.r (by decide : 5 ≤ 5),
    Nat.cast_one,Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_one,map_ofNat] using he

theorem View.late4 (h : View high 440 550 825 1100 601 w t b l u v c) :
    w.coeff 4 = 4*u+b^3 := by
  have he := h.equal (p:=high.k 4)
    (r:=Form.num 4*second 550+root.power 3) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.bEq,h.data.uEq,
    h.rows.k (by decide : 4 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_ofNat] using he

theorem View.off4 (h : View high 440 550 825 1100 1001 w t b l u v c) :
    response w 4 = 4*t^3*v+(t^2+2*t^3)*b^5 := by
  have he := h.equal (p:=high.r 4)
    (r:=Form.num 4*tau.power 3*third 825+(tau.power 2+Form.num 2*tau.power 3)*root.power 5) (by decide +kernel)
  simp only [Form.run_add,Form.run_mul,Form.run_power,Form.run_num,
    h.data.tEq,h.data.bEq,h.data.vEq,
    h.rows.r (by decide : 4 ≤ 5),
    Nat.cast_ofNat] at he
  apply C_injective
  simpa only [map_add,map_mul,map_pow,map_ofNat] using he

theorem View.off5 (h : View high 440 550 825 1100 1001 w t b l u v c) :
    response w 5 = t^3*v := by
  have he := h.equal (p:=high.r 5)
    (r:=tau.power 3*third 825) (by decide +kernel)
  simp only [Form.run_mul,Form.run_power,
    h.data.tEq,h.data.vEq,
    h.rows.r (by decide : 5 ≤ 5)] at he
  apply C_injective
  simpa only [map_mul,map_pow] using he

end J2.FourteenB
