module

public import J2.Octuple380.Normalized
public import J2.GD.Reflection
public import J2.GD.Jet.Agree

/-! # Reflection of the normalized equations -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

local notation "δ" => GD.radial

theorem shift_reflect (hp : P.natDegree ≤ n) (he : i+n+j = m) :
    reflect m (X^i*P) = X^j*reflect n P := by
  have heq := reflect_mul (X^i*P) (C (1:K))
    (natDegree_mul_le.trans (add_le_add (natDegree_X_pow (R := K) (n := i)).le hp))
    (by simp : (C (1:K)).natDegree ≤ j)
  rw [he,reflect_C,map_one,mul_one,one_mul,reflect_mul _ _ (natDegree_X_pow _).le hp,
    reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,one_mul,mul_comm _ (X^j)] at heq
  exact heq

theorem shift_zero (hp : P.natDegree ≤ n) (he : n+j = m) :
    reflect m P = X^j*reflect n P := by
  simpa using shift_reflect (i := 0) hp (by omega : 0+n+j = m)

theorem shift_scale (hp : P.natDegree ≤ n) (he : i+n+j = m) (c : K) :
    reflect m (C c*(X^i*P)) = C c*(X^j*reflect n P) := by
  rw [reflect_C_mul,shift_reflect hp he]

theorem Normal.angle_rev (h : Normal A D U B W L V a b J) :
    GD.theta 5 3 (reflect 9 A) (reflect 15 D) = C J*X^21 := by
  have he := GD.reflect_theta h.da.le h.dd.le (m := 5) (n := 3) (by decide)
  replace he := congrArg Neg.neg he
  rw [← reflect_neg,← br_theta,h.angle,show (X:K[X])*(C J*X^2) = C J*X^3 by ring,
    reflect_C_mul_X_pow,revAt_le (by decide),neg_neg] at he
  exact he.symm

theorem Normal.first_rev (h : Normal A D U B W L V a b J) :
    GD.theta 7 3 (reflect 9 A) (reflect 19 U) =
      6*C b*X^19*reflect 9 A - 7*X^20*reflect 7 B := by
  have ht : (X^2*U).natDegree ≤ 21 :=
    natDegree_mul_le.trans (add_le_add (natDegree_X_pow _).le h.du.le)
  have he := GD.reflect_theta h.da.le ht (m := 7) (n := 3) (by decide)
  replace he := congrArg Neg.neg he
  rw [← reflect_neg,← br_theta,h.first,show X*(6*C b*A*X-7*B*X^2) =
      C (6*b)*(X^2*A)-C 7*(X^3*B) by norm_num [map_ofNat]; ring,
    reflect_sub,shift_scale h.da.le (by decide : 2+9+19 = 9+21),
    shift_scale h.db (by decide : 3+7+20 = 9+21),neg_neg,
    shift_reflect h.du.le (by decide : 2+19+0 = 21),pow_zero,one_mul] at he
  rw [← he,map_mul]
  norm_num [map_ofNat]
  ring

def back (f E W : K[X]) (a b : K) :=
  f^2*(2*C a+C b^2*X)-4*C b*X^2*f*E+X^3*(3*E^2-2*f*W)

theorem Normal.second_rev (h : Normal A D U B W L V a b J) :
    let f := reflect 9 A
    let S := reflect 11 L
    3*δ f*S-f*δ S-16*f*S = back f (reflect 7 B) (reflect 5 W) a b := by
  have aa := natDegree_mul_le.trans (add_le_add h.da.le h.da.le)
  have ab := natDegree_mul_le.trans (add_le_add h.da.le h.db)
  have aw := natDegree_mul_le.trans (add_le_add h.da.le h.dw)
  have bb := natDegree_mul_le.trans (add_le_add h.db h.db)
  have he := congrArg (reflect 20) (congrArg (fun P : K[X] => X*P) h.second)
  change reflect (9+11) (X*br 1 3 A L) = reflect 20 (X*forcing A B W a b) at he
  rw [br_theta,GD.theta,reflect_neg,reflect_sub,← map_natCast C,← map_natCast C,
    reflect_C_mul,reflect_C_mul,reflect_mul _ _ ((GD.radial_le A).trans h.da.le) h.dl,
    reflect_mul _ _ h.da.le ((GD.radial_le L).trans h.dl),GD.reflect_radial h.da.le,
    GD.reflect_radial h.dl,show X*forcing A B W a b =
      C (b^2)*(X^1*(A*A))+C (2*a)*(X^2*(A*A))-C (4*b)*(X^2*(A*B))+
      (C 3*(X^3*(B*B))-C 2*(X^3*(A*W))) by unfold forcing; norm_num [map_ofNat]; ring,
    reflect_add,reflect_sub,reflect_add,reflect_sub,
    shift_scale aa (by decide : 1+(9+9)+1 = 20),
    shift_scale aa (by decide : 2+(9+9)+0 = 20),
    shift_scale ab (by decide : 2+(9+7)+2 = 20),
    shift_scale bb (by decide : 3+(7+7)+3 = 20),
    shift_scale aw (by decide : 3+(9+5)+3 = 20),
    reflect_mul _ _ h.da.le h.da.le,reflect_mul _ _ h.da.le h.db,
    reflect_mul _ _ h.db h.db,reflect_mul _ _ h.da.le h.dw] at he
  dsimp only [back]
  norm_num [map_ofNat] at he
  linear_combination he

end J2.Octuple380
