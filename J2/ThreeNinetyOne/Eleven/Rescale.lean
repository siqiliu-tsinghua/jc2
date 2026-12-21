module

public import J2.ThreeNinetyOne.Eleven.Direction

/-! # Changing the leading root to one before reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h r s t w l : K[X]} {u v z a b c d β J : K}
    {F G H : Polynomial (ResidueField O)} {U V Z A : ResidueField O}


theorem Lifted.scale (x : Lifted O f g h u v z F G H U V Z)
    (ha : Red O a A) (hn : A ≠ 0) :
    Lifted O (Good.dilate a f) (Good.dilate a g) (Good.dilate a h) u (a*v) (a^2*z)
      (Good.dilate A F) (Good.dilate A G) (Good.dilate A H) U (A*V) (A^2*Z) := by
  have hn' := ha.ne hn
  refine ⟨x.small.dilate ha,x.large.dilate ha,x.root.dilate ha,
    by rw [coeff_dilate,x.unit,pow_zero,mul_one],
    (stretch_degree _ _).trans x.df,(stretch_degree _ _).trans x.dg,
    ?_,?_,x.nonzero,x.ru,ha.mul x.rv,(ha.pow 2).mul x.rz,?_,?_,?_,?_,?_⟩
  · simpa only [map_pow] using agree_dilate x.fourth a
  · simpa only [map_pow] using agree_dilate x.fifth a
  · exact x.active.imp_right (fun t => t.imp (mul_ne_zero hn) (mul_ne_zero (pow_ne_zero 2 hn)))
  · simpa only [map_one,one_mul] using x.center.scale 1 1 a
  · simpa only [one_mul] using x.origin.scale hn' one_ne_zero
  · obtain ⟨r,s,j,hr,hj⟩ := x.second
    have hx := hr.scale 1 1 a (pow_ne_zero 2 (one_ne_zero (α:=K)))
    rw [← second_scaled] at hx
    simp only [one_mul,one_pow,map_one,div_one] at hx
    exact ⟨_,_,_,hx,mul_ne_zero hj (pow_ne_zero _ hn')⟩
  obtain ⟨r,s,j,hr,hj⟩ := x.third
  have hx := hr.scale 1 1 a (pow_ne_zero 3 (one_ne_zero (α:=K)))
  rw [← third_scaled] at hx
  simp only [one_mul,one_pow,map_one,div_one] at hx
  exact ⟨_,_,_,hx,mul_ne_zero hj (pow_ne_zero _ hn')⟩


end J2.ThreeNinetyOne.Eleven
