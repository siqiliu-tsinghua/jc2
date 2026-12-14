module

public import J2.Seventeen.Divided
public import J2.Good.OrderPower
public import J2.Good.Specialize
public import J2.GD.Jet.Linear

/-! # Two quartics with equal coefficients below degree four -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

structure Model {E : Type*} [Field E] (f g l : E[X]) : Prop extends
    Balance 3 2 28 f g l, Divided f g l where
  df : f.natDegree ≤ 11
  dg : g.natDegree ≤ 17
  dl : l.natDegree ≤ 6
  active : ¬ (f = 1 ∧ g = 1 ∧ l = 1)
  diff : ∃ c, f^3-g^2 = l*(C c*X^28)

structure Quartics {E : Type*} [Field E] (f g l A B : E[X]) : Prop extends Model f g l where
  a0 : A.coeff 0 = 1
  b0 : B.coeff 0 = 1
  left : f^3 = l*A^7
  right : g^2 = l*B^7
  shift : ∃ d, A = B+C d*X^4

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}

namespace Model
variable (h : Model f g l)
include h

omit [CharP K 7] in
theorem agree : Agree 28 (g^2) (f^3) := by
  obtain ⟨c,hc⟩ := h.diff
  apply Agree.symm
  rw [Agree,hc]
  exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

theorem second_order (x : K) :
    (2*g.rootMultiplicity x) % 7 = l.rootMultiplicity x % 7 := by
  have hp : (28:K[X]) = 0 := by
    have hz : (7:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (K[X]) 7
    linear_combination 4*hz
  have hs := h.second
  norm_num [bracket] at hs
  have hd : (↑(2:ℕ):K[X])*derivative g*l = ↑(1:ℕ)*g*derivative l := by
    apply mul_left_cancel₀ (X_ne_zero (R := K))
    rw [Nat.cast_ofNat,Nat.cast_one]
    linear_combination -hs+(g*l-f^2)*hp
  simpa only [one_mul] using orders 7 2 1 (ne_zero h.g0) (ne_zero h.l0) hd x

theorem quartics [IsAlgClosed K] : ∃ A B, Quartics f g l A B := by
  obtain ⟨B,hb,hb'⟩ := power_quotient (unit_origin_pow h.g0 2) h.l0 7 (fun x => by
    rw [order_pow (ne_zero h.g0)]
    have hd := (order_le_degree l x).trans h.dl
    have ho := h.second_order x
    exact ⟨2*g.rootMultiplicity x/7,by omega⟩)
  obtain ⟨c,hc⟩ := h.diff
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 7)
  refine ⟨B+C d*X^4,B,h,?_,hb,?_,hb',d,rfl⟩
  · simp [hb]
  rw [add_pow_char _ _ 7,mul_pow,← map_pow,hd,← pow_mul,show 4*7 = 28 by decide]
  linear_combination hc+hb'

end Model
namespace Quartics
variable (q : Quartics f g l A B)
include q

theorem first_seven : 2*f.coeff 7 = (f.coeff 1)^7+(B.coeff 1)^7 :=
  q.toDivided.test q.toBalance q.toModel.agree q.b0 q.right

theorem live : f ≠ 1 := by
  intro hf
  have hg : g = 1 := by
    have hh := q.toModel.agree
    rw [hf,one_pow,Agree,show g^2-1 = (g+1)*(g-1) by ring] at hh
    have hn : (2:K) ≠ 0 := natCast_nonzero (by decide : 0 < 2) (by decide : 2 < 7)
    refine eq_of_low_congr (k := 27) (q.dg.trans (by decide)) (by simp)
      ((xpow_cancel (f := g+1) ?_).mp hh)
    rw [eval_add,eval_one,← coeff_zero_eq_eval_zero,q.g0,one_add_one_eq_two]
    exact hn
  have he := congrArg natDegree q.right
  rw [hg,one_pow,natDegree_one,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0))] at he
  exact q.active ⟨hf,hg,by rw [eq_C_of_natDegree_eq_zero
    (show l.natDegree = 0 by omega),q.l0,map_one]⟩

omit [CharP K 7] in
theorem bounds : A.natDegree ≤ 4 ∧ B.natDegree ≤ 4 := by
  have ha := congrArg natDegree q.left
  have hb := congrArg natDegree q.right
  rw [natDegree_pow,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.a0)),
    natDegree_pow] at ha
  rw [natDegree_pow,natDegree_mul (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0)),
    natDegree_pow] at hb
  have := q.df
  have := q.dg
  omega

end Quartics

end J2.Seventeen
