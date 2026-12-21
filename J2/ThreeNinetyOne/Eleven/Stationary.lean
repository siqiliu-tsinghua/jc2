module

public import J2.ThreeNinetyOne.Eleven.PoleAt

/-! # Values at the poles when both linear coefficients vanish -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

theorem Response.stationary (hr : Response 7 37 38 h r s (secondDrive h 0 0 z) J)
    (hh : LogRow h p q) (h₀ : h.coeff 0 = 1)
    (dp : p.natDegree ≤ 4) (dq : q.natDegree ≤ 4) (hp : p ≠ 0) :
    p*s-q*r = -(C (2*J*z)*X^39*(q-5*p)) := by
  apply mul_left_cancel₀ hp
  rw [hr.clear hh h₀ dp dq]
  simp only [forcing,slope,map_zero,zero_mul,add_zero,mul_zero,zero_sub,map_mul]
  ring

theorem PoleAt.stationary (hp : PoleAt h a n) (hn : (n:K) ≠ 0)
    (hr : Response 7 37 38 h r s (secondDrive h 0 0 z) J) (h₀ : h.coeff 0 = 1) :
    r.eval (place a) = 2*J*z*(place a)^39 := by
  obtain ⟨p,q,hh,dp,dq,hn',hx,hy⟩ := hp.active hn
  have he := congrArg (eval (place a)) (hr.stationary hh h₀ dp dq hn')
  rw [eval_sub,eval_mul,hx,zero_mul,zero_sub,eval_mul,eval_neg,eval_mul,eval_mul,
    eval_C,eval_pow,eval_X,eval_sub,eval_mul,hx,mul_zero,sub_zero,neg_inj] at he
  exact mul_left_cancel₀ hy (he.trans (mul_comm ..))

theorem Response.top_drop (hr : Response 7 37 38 h r s (secondDrive h 0 0 z) J)
    (hh : LogRow h p q) (h₀ : h.coeff 0 = 1) {d : ℕ} (hd : d ≤ 4)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d) (hp : p ≠ 0)
    (hz : 2*J*z ≠ 0) : (q-5*p).coeff d = 0 := by
  have he := hr.stationary hh h₀ (dp.trans hd) (dq.trans hd) hp
  have ds := hr.ds
  have dr := hr.dr
  have hv : (p*s-q*r).natDegree < 39+d := by
    rw [show 39+d = 38+d+1 by omega]
    apply Nat.lt_succ_iff.mpr
    compute_degree; omega
  have hw := coeff_eq_zero_of_natDegree_lt hv
  rw [he,coeff_neg,neg_eq_zero,mul_assoc,coeff_C_mul,add_comm 39,coeff_X_pow_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left hz

variable [CharP K 7]

theorem PoleAt.prefix_value (hp : PoleAt h a n) (ha : a ≠ 0) (hn : (n:K) ≠ 0)
    (hr : Response 7 37 38 h r s (secondDrive h 0 0 z) J) (h₀ : h.coeff 0 = 1)
    (ht : Agree 6 h t) (dt : t.natDegree ≤ 5) :
    r.coeff 0 * a^4 * (a^5*t.eval (place a))^7 = -(2*J*z) := by
  have he := hp.stationary hn hr h₀
  rw [hr.prefix h₀ ht dt,eval_mul,eval_C,eval_pow] at he
  rw [mul_pow]
  calc
    _ = a^39*(r.coeff 0*t.eval (place a)^7) := by ring
    _ = _ := by rw [he,place]; field_simp

theorem char_ne (n : ℕ) (h : ¬ 7 ∣ n) : (n:K) ≠ 0 :=
  (CharP.cast_eq_zero_iff K 7 n).not.mpr h

theorem char_ne_one (n : ℕ) (hn : 1 ≤ n) (h : ¬ 7 ∣ n-1) : (n:K) ≠ 1 := by
  have hh := char_ne (K:=K) (n-1) h
  rw [Nat.cast_sub hn,Nat.cast_one] at hh
  exact sub_ne_zero.mp hh

end J2.ThreeNinetyOne.Eleven
