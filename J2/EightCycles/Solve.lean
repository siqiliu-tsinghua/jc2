module

public import J2.EightCycles.Balance

/-! # Triangular solution for the two reversed polynomials -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g l : Polynomial K} {x y z u : K}

structure Solved (f g : K[X]) (x y z : K) : Prop where
  g1 : g.coeff 1 = 28*x/19
  f1 : f.coeff 1 = 42*x/19
  g2 : g.coeff 2 = 2*(406*x^2+1083*y)/1805
  f2 : f.coeff 2 = 3*(896*x^2+1083*y)/1805
  g3 : g.coeff 3 = -4*(4536*x^3-172197*x*y-274360*z)/1063145
  f3 : f.coeff 3 = 16*(18046*x^3+152703*x*y+102885*z)/1063145
  g4 : g.coeff 4 = (23765616*x^4-188234064*x^2*y+1916404600*x*z+763550739*y^2)/3736954675
  f4 : f.coeff 4 = -3*(7567056*x^4-693518544*x^2*y-2379387100*x*z-1054427211*y^2)/3736954675
  g5 : g.coeff 5 = -24*(372925224*x^5-2992861836*x^3*y+5369362380*x^2*z+6197545476*x*y^2-36188186885*y*z)/3053091969475
  f5 : f.coeff 5 = 6*(727351632*x^5-9793109808*x^3*y+219536150180*x^2*z+171965466513*x*y^2+689865942390*y*z)/3053091969475
  f6 : f.coeff 6 = (8950205376*x^6-13579159248*x^4*y-235871161920*x^3*z-312620599440*x^2*y^2+17674803869940*x*y*z+1871462861289*y^3+22061051650400*z^2)/39690195603175
  f7 : f.coeff 7 = 4*z*(23765616*x^4-188234064*x^2*y+1916404600*x*z+763550739*y^2)/48580410775
  f8 : f.coeff 8 = -24*z*(372925224*x^5-2992861836*x^3*y+5369362380*x^2*z+6197545476*x*y^2-36188186885*y*z)/39690195603175

set_option maxHeartbeats 2400000 in
theorem System.solve (h : System f g l) :
    Solved f g (l.coeff 1) (l.coeff 2) (l.coeff 3) := by
  let x := l.coeff 1
  let y := l.coeff 2
  let z := l.coeff 3
  have hl (j : ℕ) (hj : 3 < j) : l.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (h.low.trans_lt hj)
  have hg (j : ℕ) (hj : 5 < j) : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (h.dg.trans_lt hj)
  have e1 := h.row 1
  have t1 := h.jet.recurrence 1 (by decide)
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl] at e1 t1
  have g1 : g.coeff 1 = 28*x/19 := by
    linear_combination (13*t1-2*e1)/19
  rw [g1] at e1
  have f1 : f.coeff 1 = 42*x/19 := by
    linear_combination -e1/13
  have e2 := h.row 2
  have t2 := h.jet.recurrence 2 (by decide)
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1] at e2 t2
  have g2 : g.coeff 2 = 2*(406*x^2+1083*y)/1805 := by
    linear_combination (13*t2-4*e2)/50
  rw [g2] at e2
  have f2 : f.coeff 2 = 3*(896*x^2+1083*y)/1805 := by
    linear_combination -e2/13
  have e3 := h.row 3
  have t3 := h.jet.recurrence 3 (by decide)
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2] at e3 t3
  have g3 : g.coeff 3 = -4*(4536*x^3-172197*x*y-274360*z)/1063145 := by
    linear_combination (13*t3-6*e3)/93
  rw [g3] at e3
  have f3 : f.coeff 3 = 16*(18046*x^3+152703*x*y+102885*z)/1063145 := by
    linear_combination -e3/13
  have e4 := h.row 4
  have t4 := h.jet.recurrence 4 (by decide)
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2,g3,f3] at e4 t4
  have g4 : g.coeff 4 = (23765616*x^4-188234064*x^2*y+1916404600*x*z+763550739*y^2)/3736954675 := by
    linear_combination (13*t4-8*e4)/148
  rw [g4] at e4
  have f4 : f.coeff 4 = -3*(7567056*x^4-693518544*x^2*y-2379387100*x*z-1054427211*y^2)/3736954675 := by
    linear_combination -e4/13
  have e5 := h.row 5
  have t5 := h.jet.recurrence 5 (by decide)
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2,g3,f3,g4,f4] at e5 t5
  have g5 : g.coeff 5 = -24*(372925224*x^5-2992861836*x^3*y+5369362380*x^2*z+6197545476*x*y^2-36188186885*y*z)/3053091969475 := by
    linear_combination (13*t5-10*e5)/215
  rw [g5] at e5
  have f5 : f.coeff 5 = 6*(727351632*x^5-9793109808*x^3*y+219536150180*x^2*z+171965466513*x*y^2+689865942390*y*z)/3053091969475 := by
    linear_combination -e5/13
  have e6 := h.row 6
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2,g3,f3,g4,f4,g5,f5] at e6
  have f6 : f.coeff 6 = (8950205376*x^6-13579159248*x^4*y-235871161920*x^3*z-312620599440*x^2*y^2+17674803869940*x*y*z+1871462861289*y^3+22061051650400*z^2)/39690195603175 := by
    linear_combination -e6/13
  have e7 := h.row 7
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2,g3,f3,g4,f4,g5,f5,f6] at e7
  have f7 : f.coeff 7 = 4*z*(23765616*x^4-188234064*x^2*y+1916404600*x*z+763550739*y^2)/48580410775 := by
    linear_combination -e7/13
  have e8 := h.row 8
  norm_num [coeff_product,radial_coeff,Finset.sum_range_succ,
    h.data.g0,
    h.data.l0,
    show l.coeff 1 = x from rfl,
    show l.coeff 2 = y from rfl,
    show l.coeff 3 = z from rfl,
    hg,hl,g1,f1,g2,f2,g3,f3,g4,f4,g5,f5,f6,f7] at e8
  have f8 : f.coeff 8 = -24*z*(372925224*x^5-2992861836*x^3*y+5369362380*x^2*z+6197545476*x*y^2-36188186885*y*z)/39690195603175 := by
    linear_combination -e8/13
  exact ⟨g1,f1,g2,f2,g3,f3,g4,f4,g5,f5,f6,f7,f8⟩

end J2.EightCycles
