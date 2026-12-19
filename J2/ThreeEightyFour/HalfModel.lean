module

public import J2.ThreeEightyFour.HalfContract
public import J2.Cover.Orbit
public import J2.Good.Specialize
public import J2.GD.Jet.Linear
public import J2.GD.Jet.Agree

/-! # The two cubics of the half-step reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good GD

structure Model {E : Type*} [Field E] [CharP E 19] (f g l : E[X]) : Prop extends
    Balance 3 2 57 f g l where
  raw : Reduced f g l
  df : f.natDegree ≤ 23
  dg : g.natDegree ≤ 34
  dl : l.natDegree ≤ 12
  active : ¬ (f = 1 ∧ g = 1 ∧ l = 1)
  diff : ∃ c, f^3-g^2 = l*(C c*X^57)

structure Cubics {E : Type*} [Field E] [CharP E 19] (f g l A B : E[X]) : Prop extends Model f g l where
  a0 : A.coeff 0 = 1
  b0 : B.coeff 0 = 1
  left : f^3 = l*A^19
  right : g^2 = l*B^19
  shift : ∃ d, A = B+C d*X^3

variable {K : Type*} [Field K] [CharP K 19] {f g l A B : Polynomial K}

namespace Model
variable (h : Model f g l)
include h

theorem agree : Agree 57 (g^2) (f^3) := by
  obtain ⟨c,hc⟩ := h.diff
  apply Agree.symm
  rw [Agree,hc]
  exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

theorem second_order (x : K) :
    (2*g.rootMultiplicity x) % 19 = l.rootMultiplicity x % 19 := by
  have hp : (57:K[X]) = 0 := by
    have hz : (19:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (K[X]) 19
    linear_combination 3*hz
  have hs := h.second
  norm_num [bracket] at hs
  have hd : (↑(2:ℕ):K[X])*derivative g*l = ↑(1:ℕ)*g*derivative l := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [Nat.cast_ofNat,Nat.cast_one]
    linear_combination -hs+(g*l-f^2)*hp
  simpa only [one_mul] using orders 19 2 1 (ne_zero h.g0) (ne_zero h.l0) hd x

theorem cubics [IsAlgClosed K] : ∃ A B, Cubics f g l A B := by
  obtain ⟨B,hb,hb'⟩ := power_quotient (unit_origin_pow h.g0 2) h.l0 19 (fun x => by
    rw [order_pow (ne_zero h.g0)]
    have hd := (order_le_degree l x).trans h.dl
    have ho := h.second_order x
    exact ⟨2*g.rootMultiplicity x/19,by omega⟩)
  obtain ⟨c,hc⟩ := h.diff
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 19)
  refine ⟨B+C d*X^3,B,h,?_,hb,?_,hb',d,rfl⟩
  · simp [hb]
  rw [add_pow_char _ _ 19,mul_pow,← map_pow,hd,← pow_mul,show 3*19 = 57 by decide]
  linear_combination hc+hb'

end Model
namespace Cubics
variable (q : Cubics f g l A B)
include q

theorem live : f ≠ 1 := by
  intro hf
  have hg : g = 1 := by
    have hh := q.toModel.agree
    rw [hf,one_pow,Agree,show g^2-1 = (g+1)*(g-1) by ring] at hh
    have hn : (2:K) ≠ 0 := natCast_nonzero (by decide : 0 < 2) (by decide : 2 < 19)
    refine eq_of_low_congr (k := 56) (q.dg.trans (by decide)) (by simp)
      ((xpow_cancel (f := g+1) ?_).mp hh)
    rw [eval_add,eval_one,← coeff_zero_eq_eval_zero,q.g0,one_add_one_eq_two]
    exact hn
  have he := congrArg natDegree q.right
  rw [hg,one_pow,natDegree_one,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0))] at he
  exact q.active ⟨hf,hg,by rw [eq_C_of_natDegree_eq_zero
    (show l.natDegree = 0 by omega),q.l0,map_one]⟩

theorem bounds : A.natDegree ≤ 3 ∧ B.natDegree ≤ 3 := by
  have ha := congrArg natDegree q.left
  have hb := congrArg natDegree q.right
  rw [natDegree_pow,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.a0)),
    natDegree_pow] at ha
  rw [natDegree_pow,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0)),
    natDegree_pow] at hb
  have := q.df
  have := q.dg
  omega

theorem orders_at (x : K) :
    3*f.rootMultiplicity x = l.rootMultiplicity x+19*A.rootMultiplicity x ∧
    2*g.rootMultiplicity x = l.rootMultiplicity x+19*B.rootMultiplicity x := by
  have ha := congrArg (fun F : K[X] => F.rootMultiplicity x) q.left
  have hb := congrArg (fun F : K[X] => F.rootMultiplicity x) q.right
  rw [order_pow (ne_zero q.f0),rootMultiplicity_mul
    (mul_ne_zero (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.a0))),order_pow (ne_zero q.a0)] at ha
  rw [order_pow (ne_zero q.g0),rootMultiplicity_mul
    (mul_ne_zero (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0))),order_pow (ne_zero q.b0)] at hb
  exact ⟨ha,hb⟩

theorem together (x : K) (ha : 0 < A.rootMultiplicity x) (hb : 0 < B.rootMultiplicity x) :
    A = B := by
  have ht := (rootMultiplicity_pos (ne_zero q.a0)).mp ha
  have hs := (rootMultiplicity_pos (ne_zero q.b0)).mp hb
  have hx : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (q.a0.symm.trans ((coeff_zero_eq_eval_zero A).trans ht))
  obtain ⟨d,hd⟩ := q.shift
  rw [IsRoot,hd,eval_add,hs,eval_mul,eval_C,eval_pow,eval_X,zero_add] at ht
  rw [hd,(mul_eq_zero.mp ht).resolve_right (pow_ne_zero 3 hx),map_zero,zero_mul,add_zero]

theorem relation : Relation f A B :=
  q.raw.relation (ne_zero q.f0) (ne_zero q.g0) (ne_zero q.b0) q.left q.right

end Cubics

end J2.ThreeEightyFour.Half
