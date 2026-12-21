module

public import J2.ThreeNinetyOne.Eleven.ResponsePole

/-! # Active roots of a small logarithmic derivative -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

/-- Root of the normalized linear factor with coefficient a. -/
def place (a : K) := -a⁻¹

theorem place_ne (ha : a ≠ 0) : place a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)

theorem linear_place (ha : a ≠ 0) (b : K) : (L b).eval (place a) = (a-b)/a := by
  rw [linear,eval_add,eval_one,eval_mul,eval_C,eval_X,place]
  field_simp
  ring

theorem at_self (ha : a ≠ 0) : (L a).eval (place a) = 0 := by
  rw [linear_place ha,sub_self,zero_div]

theorem at_other (ha : a ≠ 0) (hn : a ≠ b) : (L b).eval (place a) ≠ 0 := by
  rw [linear_place ha]
  exact div_ne_zero (sub_ne_zero.mpr hn) ha

def PoleAt (h : K[X]) (a : K) (n : ℕ) : Prop :=
  ∃ p q, LogRow h p q ∧ p.natDegree ≤ 4 ∧ q.natDegree ≤ 4 ∧
    p.eval (place a) = 0 ∧ (GD.radial p).eval (place a) ≠ 0 ∧
    q.eval (place a) = (n:K)*(GD.radial p).eval (place a)

theorem PoleAt.make (ha : a ≠ 0) (he : h = L a^n*f) (hr : LogRow f p q)
    (dp : p.natDegree ≤ 3) (dq : q.natDegree ≤ 3) (hp : p.eval (place a) ≠ 0) :
    PoleAt h a n := by
  rw [he]
  have h₁ : (L a).natDegree ≤ 1 := by unfold linear; compute_degree
  have h₂ := (GD.radial_le _).trans h₁
  have hx : (GD.radial (L a*p)).eval (place a) = -p.eval (place a) := by
    rw [GD.radial,derivative_mul,eval_mul,eval_X,eval_add,eval_mul,eval_mul,at_self ha,
      zero_mul,add_zero,linear,derivative_add,derivative_one,derivative_C_mul,
      derivative_X,mul_one,zero_add,eval_C,place]
    field_simp
  refine ⟨_,_,(LogRow.power (L a) n).mul hr,by compute_degree; omega,?_,
    by rw [eval_mul,at_self ha,zero_mul],hx.symm ▸ neg_ne_zero.mpr hp,?_⟩
  · compute_degree; omega
  rw [eval_add,eval_mul,eval_mul,eval_mul,at_self ha,zero_mul,add_zero,eval_natCast,hx]
  simp only [GD.radial,linear,derivative_add,derivative_one,derivative_C_mul,derivative_X,
    zero_add,mul_one,eval_mul,eval_X,eval_C,place]
  field_simp

theorem PoleAt.pair (ha : a ≠ 0) (hn : a ≠ b)
    (he : h = L a^n*L b^m) : PoleAt h a n := by
  have hl : (L b).natDegree ≤ 1 := by unfold linear; compute_degree
  have hd := (GD.radial_le _).trans hl
  exact make ha he (LogRow.power _ _) (hl.trans (by decide)) (by compute_degree; omega)
    (at_other ha hn)

theorem PoleAt.triple (ha : a ≠ 0) (hb : a ≠ b) (hc : a ≠ c)
    (he : h = L a^n*(L b^m*L c^k)) : PoleAt h a n := by
  have hb' : (L b).natDegree ≤ 1 := by unfold linear; compute_degree
  have hc' : (L c).natDegree ≤ 1 := by unfold linear; compute_degree
  have hd := (GD.radial_le _).trans hb'
  have hd' := (GD.radial_le _).trans hc'
  exact make ha he ((LogRow.power _ _).mul (LogRow.power _ _)) (by compute_degree; omega)
    (by compute_degree; omega) (by
      rw [eval_mul]; exact mul_ne_zero (at_other ha hb) (at_other ha hc))

theorem PoleAt.active (hp : PoleAt h a n) (hn : (n:K) ≠ 0) :
    ∃ p q, LogRow h p q ∧ p.natDegree ≤ 4 ∧ q.natDegree ≤ 4 ∧ p ≠ 0 ∧
      p.eval (place a) = 0 ∧ q.eval (place a) ≠ 0 := by
  obtain ⟨p,q,hh,dp,dq,hx,hd,he⟩ := hp
  refine ⟨p,q,hh,dp,dq,?_,hx,he.symm ▸ mul_ne_zero hn hd⟩
  intro hz
  simp [GD.radial,hz] at hd

variable [CharP K 7]

theorem PoleAt.source (hp : PoleAt h a n) (hn : (n:K) ≠ 0)
    (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hne : J ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) (h₀ : h.coeff 0 = 1)
    (ht : Agree 6 h t) (dt : t.natDegree ≤ 5) (hc : t.eval (place a) ≠ 0) :
    J ≠ 0 := by
  obtain ⟨_,_,hh,dp,dq,hn',hx,hy⟩ := hp.active hn
  rintro rfl
  exact hc (hr.pole (hne.resolve_left (by simp)) hh h₀ dp dq hn' ht dt hx hy)

theorem PoleAt.moves (hp : PoleAt h a n) (ha : a ≠ 0) (hn : (n:K) ≠ 0)
    (hm : (n:K) ≠ 1) (hr : Response 7 37 38 h r s (secondDrive h u v z) J)
    (hj : J ≠ 0) (h₀ : h.coeff 0 = 1) : v = a*u := by
  obtain ⟨p,q,hh,dp,dq,hx,hd,he⟩ := hp
  have hv := hr.moving_pole hj hh h₀ dp dq (place_ne ha) hx
    (by rw [he]; exact mul_ne_zero hn hd)
    (by rw [he]; exact fun e => hm (mul_right_cancel₀ hd (e.trans (one_mul _).symm)))
    (show (8:K) ≠ 0 from (CharP.cast_eq_zero_iff K 7 8).not.mpr (by decide))
  rw [place] at hv
  field_simp at hv
  linear_combination -hv

end J2.ThreeNinetyOne.Eleven
