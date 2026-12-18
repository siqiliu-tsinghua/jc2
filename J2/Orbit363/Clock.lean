module

public import J2.Orbit363.Mixed
public import J2.GD.Positive.Positions
public import J2.Cover.Full

/-! # Compressing the clock and removing three distinct orbit factors -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {f A B T R S : K[X]} {z t u a b y J ν Λ μ w : K}
open GD


def clockCubic (a b y : K) : K[X] := (X-C y)*((X-C a)*(X-C b))

def quad (a b y : K) : K[X] :=
  -24*(X-C a)*(X-C b)-3*(X-C y)*(X-C b)+4*(X-C y)*(X-C a)

def clockOp (a b y : K) (T : K[X]) :=
  (clockCubic a b y+X*quad a b y)*T+11*X*clockCubic a b y*derivative T

private theorem shrink (h : Clock 7 11 (X*expand K 4 A) (X*expand K 4 R) 1) :
    4*(R+11*X*derivative R)*A-28*X*R*derivative A+A = 0 := by
  apply expand_injective (by decide : 0 < 4)
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  have he := h.eqn
  rw [derivative_mul,derivative_X,derivative_mul,derivative_X,
    derivative_expand,derivative_expand] at he
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,map_one] at he
  simp only [map_sub,map_add,map_mul,expand_X,map_ofNat,map_zero]
  linear_combination -he

private theorem remove (he : A = (X-C y)^5*((X-C a)^2*(X-C b)))
    (hr : R = clockCubic a b y*T) (hn : A ≠ 0)
    (hc : 4*(R+11*X*derivative R)*A-28*X*R*derivative A+A = 0) :
    4*clockOp a b y T+1 = 0 := by
  apply mul_right_cancel₀ hn
  rw [he,hr,clockCubic] at hc
  rw [he,clockOp,clockCubic,quad]
  simp only [derivative_mul,derivative_pow,derivative_X_sub_C,Nat.cast_ofNat,
    map_ofNat,Nat.reduceSub] at hc
  generalize X-C y = Y, X-C a = L, X-C b = M at hc ⊢
  linear_combination hc

variable [CharZero K]

namespace Mixed
variable (e : Mixed f A z t u)
include e

theorem cover (h : Clock 7 11 f S 1) :
    ∃ R, R.natDegree ≤ 5 ∧ Clock 7 11 f (X*expand K 4 R) 1 := by
  have hn : 0 < A.natDegree := by rw [e.degree]; decide
  obtain ⟨κ,hκ⟩ := orbit_part_exists (m := 7) (n := 11) (k := 5) e.orbit
    (by decide) hn (by decide) (by rw [e.orbit.total,e.degree])
  obtain ⟨a,_,ha⟩ := Part.scalar hκ (by decide) h.source
  obtain ⟨b,hs⟩ := Part.form hκ (e.orbit.centered (by decide) hn) h ha
  refine ⟨C a+C b*κ,?_,?_⟩
  · exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans_eq
      (hκ.data e.orbit.pp).2))
  rw [map_add,map_mul,expand_C,expand_C,mul_add,mul_comm X (C a),mul_left_comm X (C b),← hs]
  exact h

variable [IsAlgClosed K]

private theorem zero (h : Clock 7 11 f (X*expand K 4 R) 1) (ha : A.IsRoot a) :
    R.IsRoot a := by
  have hn : a ≠ 0 := by rintro rfl; exact e.orbit.nz ha
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  have hx' : x ≠ 0 := by rintro rfl; simp [hn.symm] at hx
  have hh := (h.at_root (z := x) (by
    rw [IsRoot,e.orbit.split,eval_mul,expand_eval,hx,show A.eval a = 0 from ha,mul_zero])).1
  rw [IsRoot,eval_mul,eval_X,expand_eval,hx] at hh
  exact (mul_eq_zero.mp hh).resolve_left hx'

private theorem factors_clock (h : Clock 7 11 f (X*expand K 4 R) 1) :
    clockCubic (t^4) u (z^4) ∣ R := by
  obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr (e.zero h (a := z^4) (by simp [IsRoot,e.shape]))
  have ht := e.zero h (a := t^4) (by simp [IsRoot,e.shape])
  rw [IsRoot,hG,eval_mul,eval_sub,eval_X,eval_C] at ht
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr (show G.IsRoot (t^4) from
    (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr e.tx))
  have hu := e.zero h (a := u) (by simp [IsRoot,e.shape])
  rw [IsRoot,hG,hT] at hu
  simp only [eval_mul,eval_sub,eval_X,eval_C] at hu
  obtain ⟨W,hW⟩ := dvd_iff_isRoot.mpr (show T.IsRoot u from
    (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left
      (sub_ne_zero.mpr e.zu.symm))).resolve_left (sub_ne_zero.mpr e.tu.symm))
  exact ⟨W,by rw [clockCubic,hG,hT,hW]; ring⟩

theorem compressed (h : Clock 7 11 f S 1) :
    ∃ T, T.natDegree ≤ 2 ∧ 4*clockOp (t^4) u (z^4) T+1 = 0 := by
  obtain ⟨R,hr,hc⟩ := e.cover h
  obtain ⟨T,ht⟩ := e.factors_clock hc
  have hn : T ≠ 0 := fun hz => hc.nonzero (by rw [ht,hz,mul_zero,map_zero,mul_zero])
  have hm := (monic_X_sub_C (t^4)).mul (monic_X_sub_C u)
  rw [ht,clockCubic,natDegree_mul ((monic_X_sub_C (z^4)).mul hm).ne_zero hn,
    natDegree_mul (X_sub_C_ne_zero _) hm.ne_zero,natDegree_X_sub_C,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C,natDegree_X_sub_C] at hr
  rw [e.orbit.split,pow_one] at hc
  exact ⟨T,by omega,remove e.shape ht e.orbit.ne (shrink hc)⟩

end Mixed

end J2.Orbit363
