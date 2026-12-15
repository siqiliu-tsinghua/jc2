module

public import J2.MixedOrbit.Pivots
public import J2.MixedOrbit.Input

/-! # Assign the physical data to the two-centre coefficient slots -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {E : Term.Env K} {s : Family K}

def tailAt (x : K) (s : Family K) :=
  Physical.tail s.time (lead (val x mu)) s.lin s.cubic

def coordinates (x : K) (s : Family K) : Term.Env K :=
  ⟨x,fun j =>
    if j < 8 then s.lin.coeff j
    else if j = 8 then s.outer.b else if j = 9 then s.outer.d
    else if j < 19 then s.first.coeff (j-10)
    else if j = 19 then s.outer.k else if j = 20 then s.inner.b
    else if j = 21 then s.inner.d else if j = 22 then s.inner.k
    else if j < 48 then s.second.coeff (j-23)
    else if j < 60 then s.rest.coeff (j-48)
    else if j = 60 then s.time^2
    else if j < 72 then (tailAt x s).coeff (j-61)
    else s.third.coeff (j-72)⟩

structure Assigned (E : Term.Env K) (s : Family K) : Prop where
  u : View E (.slots 0 7) s.lin
  n : View E (.slots 10 8) s.first
  m : View E (.slots 23 24) s.second
  v : View E (.slots 48 11) s.rest
  h : View E (.slots 61 10) (tailAt E.x s)
  t : View E (.slots 72 23) s.third
  b : E.z 8 = s.outer.b
  d : E.z 9 = s.outer.d
  k : E.z 19 = s.outer.k
  bi : E.z 20 = s.inner.b
  di : E.z 21 = s.inner.d
  ki : E.z 22 = s.inner.k
  time : E.z 60 = s.time^2

set_option maxHeartbeats 650000 in
theorem assigned {x : K} (g : Candidate x s) : Assigned (coordinates x s) s := by
  refine ⟨View.slots g.basic.du (by decide) ?_,View.slots g.basic.dn (by decide) ?_,
    View.slots g.basic.dm (by decide) ?_,View.slots g.dr (by decide) ?_,
    View.slots g.tail (by decide) ?_,View.slots g.dn (by decide) ?_,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    clear g
    intro i hi
    interval_cases i <;> rfl

theorem Assigned.linear (a : Assigned E s) (g : Candidate E.x s) : Term.Holds E linearSystem := by
  rw [linearSystem,Term.holds_append]
  have hf := profile_view E
  refine ⟨linear_eq hf a.u a.n (degree _).le g.basic.du g.basic.one g.outer.head.small ?_,?_⟩
  · rw [Term.eval_lit,Term.eval_lit,Term.eval_lit,Term.eval_input _ (by decide),
      Term.eval_input _ (by decide),Term.eval_input _ (by decide),a.b,a.d,a.k]
    exact g.outer.head.first
  simp only [innerLinear,Term.holds_cons,Term.holds_nil,Term.eval_mul,Term.eval_sub,Term.eval_add,
    inner_top hf,inner_lin hf a.u,Term.eval_lit,sub_eq_zero,and_true]
  rw [Term.eval_input _ (by decide),Term.eval_input _ (by decide),Term.eval_input _ (by decide),
    a.bi,a.di,a.ki]
  repeat' rw [Term.eval_ofNat]
  norm_num
  have h := g.inner.head.first
  exact ⟨h.zero,h.one,h.two,h.three⟩

variable [CharP K 61]

theorem Assigned.solved_view (a : Assigned E s) (hx : val E.x modulus = 0) (g : Candidate E.x s) :
    View E solved s.lin := by
  intro i
  rw [solved]
  split
  next hi =>
    rw [← recover hx (a.linear g) _ (by omega),← a.u i,Sequence.slots,ite_eq_left hi,Nat.zero_add,
      Term.eval_input E (by omega)]
  next hi =>
    rw [Term.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (g.basic.du.trans_lt (by omega))]

theorem Assigned.quadratic (a : Assigned E s) (hx : val E.x modulus = 0) (g : Candidate E.x s) :
    Term.Holds E quadSystem := by
  have hl := recover hx (a.linear g)
  have hf := profile_view E
  have hu := a.solved_view hx g
  have hv : View E corr (s.quad (val E.x mu)) := (common_view E).prod a.v
  have ht : Term.eval E (.input 60) = s.time^2 := (Term.eval_input _ (by decide)).trans a.time
  rw [quadSystem,Term.holds_append]
  refine ⟨quadratic_eq hf hu hv a.m ht (degree _).le g.basic.du g.basic.dv
    g.basic.two g.basic.dispersion ?_,?_⟩
  · rw [Term.eval_lit,Term.eval_lit,Term.eval_lit,Term.eval_lit,← hl 8 (by decide),
      ← hl 9 (by decide),Term.eval_input _ (by decide),a.b,a.d,a.k]
    exact g.outer.head.second
  simp only [insideQuad,Term.holds_cons,Term.holds_nil,Term.eval_mul,Term.eval_sub,Term.eval_add,
    inner_top hf,inner_lin hf hu,inner_quad hf hu hv,Term.eval_lit,sub_eq_zero,and_true]
  rw [← hl 20 (by decide),← hl 21 (by decide),Term.eval_input _ (by decide),a.bi,a.di,a.ki]
  repeat' rw [Term.eval_ofNat]
  norm_num
  have h := g.inner.head.second
  exact ⟨by rw [h.zero,sq,← mul_assoc]; rfl,h.one,h.two,h.three⟩

def part : Sequence := fun i => if i ≤ 11 then quadValue i else 0
def restored := common.prod part
def high := (Sequence.slots 61 10).diff
  (((profile.prod profile).prod solved.deriv).scalar (quadValue 12))

theorem Assigned.restored (a : Assigned E s) (hx : val E.x modulus = 0) (g : Candidate E.x s) :
    View E Data.restored (s.quad (val E.x mu)) ∧ View E high s.cubic := by
  have h := (recover_quad hx (a.quadratic hx g)).1
  have ht : Term.eval E (quadValue 12) = s.time^2 := (h 12 (by decide)).symm.trans a.time
  refine ⟨(common_view E).prod (show View E part s.rest from ?_),?_⟩
  · intro i
    rw [part]
    split
    next hi =>
      rw [← h i (by omega),← a.v i,Sequence.slots,ite_eq_left hi,Term.eval_input E (by omega)]
    next hi =>
      rw [Term.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (g.dr.trans_lt (by omega))]
  have hf := profile_view E
  have he := a.h.diff (((hf.prod hf).prod (a.solved_view hx g).deriv).scalar (quadValue 12))
  rw [tailAt,Physical.tail,ht,map_pow,← sq,← mul_assoc,add_sub_cancel_right] at he
  exact he

end Data

end J2.MixedOrbit
