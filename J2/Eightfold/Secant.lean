module

public import J2.Eightfold.Ordinates

/-! # The cubic and its first divided differences after a change of coordinate -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K} {r s d t : K} {i j k x y z Y N : K}

namespace Pencil

def cubic (a b c e x : K) := a+b*x+c*x^2+e*x^3
def slope (b c e x : K) := b+2*c*x+3*e*x^2
def secant (b c e x y : K) := b+c*(x+y)+e*(x^2+x*y+y^2)

def test (x y z i j k Y N a b c e : K) :=
  Y*cubic a b c e x +
    N*(i*slope b c e x + j*secant b c e x y + k*secant b c e x z)

structure Expansion (D : K[X]) (w d a b c e : K) : Prop where
  eval : ∀ x, D.eval (w+d*x) = cubic a b c e x
  diff : ∀ x, d*(derivative D).eval (w+d*x) = slope b c e x

omit [CharZero K] in
theorem expansion (hd : D.natDegree = 3) (hn : d ≠ 0) (w : K) :
    ∃ a b c e : K, e ≠ 0 ∧ Expansion D w d a b c e := by
  let G := D.comp (C d*X+C w)
  have hg : G.natDegree = 3 := by
    rw [show G = D.comp (C d*X+C w) from rfl,natDegree_comp,hd,
      natDegree_add_eq_left_of_natDegree_lt (by simp [natDegree_C_mul hn]),
      natDegree_C_mul hn,natDegree_X]
  have hh : G = C (G.coeff 0) + C (G.coeff 1)*X + C (G.coeff 2)*X^2 +
      C (G.coeff 3)*X^3 := by
    simpa only [hg,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
      using G.as_sum_range_C_mul_X_pow
  refine ⟨G.coeff 0,G.coeff 1,G.coeff 2,G.coeff 3,?_,?_,?_⟩
  · rw [← hg]
    exact leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hg; contradiction)
  · intro x
    have ht : G.eval x = D.eval (w+d*x) := by simp [G,eval_comp,add_comm]
    rw [← ht,hh]
    simp [cubic]
  · intro x
    have ht : (derivative G).eval x = d*(derivative D).eval (w+d*x) := by
      simp [G,derivative_comp,derivative_mul,eval_comp,add_comm]
    rw [← ht,hh]
    norm_num [slope,derivative_mul,derivative_pow]
    ring

omit [CharZero K] in
theorem constraints {U V W : K} (g : Roots F U V W) (p : LowProduct F G D)
    (h : Expansion D w d a b c e) (ht : t ≠ 0)
    (hu : U = w+d*x) (hv : V = w+d*y) (hw : W = w+d*z)
    (hi : res F G U = t*i) (hj : res F G V = t*j) (hk : res F G W = t*k)
    (hy : N*d*(G /ₘ F).eval U = t*Y) :
    test x y z i j k Y N a b c e = 0 := by
  have hd : D.eval U = cubic a b c e x := by rw [hu,h.eval]
  have hd' : d*(derivative D).eval U = slope b c e x := by rw [hu,h.diff]
  have hl : d*(D.eval U-D.eval V) = (U-V)*secant b c e x y := by
    rw [hu,hv,h.eval,h.eval]
    unfold cubic secant
    ring
  have hr : d*(D.eval U-D.eval W) = (U-W)*secant b c e x z := by
    rw [hu,hw,h.eval,h.eval]
    unfold cubic secant
    ring
  have hm := p.equation g
  rw [hi,hj,hk] at hm
  apply mul_left_cancel₀ (mul_ne_zero ht
    (mul_ne_zero (sub_ne_zero.mpr g.uv) (sub_ne_zero.mpr g.uw)))
  unfold test
  rw [← hd,← hd']
  linear_combination N*d*hm - (U-V)*(U-W)*D.eval U*hy -
    N*t*j*(U-W)*hl - N*t*k*(U-V)*hr

end Pencil

end J2.Eightfold
