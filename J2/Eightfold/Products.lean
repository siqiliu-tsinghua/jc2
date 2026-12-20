module

public import J2.Eightfold.Point

/-! # Equations on a cubic multiplier with a linear remainder -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K}

structure LowProduct (F V D : K[X]) : Prop where
  degree : D.natDegree = 3
  data : ∃ R G : K[X], R.natDegree ≤ 1 ∧ R = D*V-G*F^2

namespace LowProduct

omit [CharZero K]

theorem expand (g : Roots F u v w) (hr : R.natDegree ≤ 1) (he : R = D*V-G*F^2) :
    R = parts u v w (res F V u*D.eval u) (res F V v*D.eval v) (res F V w*D.eval w) := by
  have h (x : K) (hx : F.eval x = 0) (hn : (derivative F).eval x ≠ 0) :
      R.eval x = res F V x * D.eval x * (derivative F).eval x := by
    rw [he,eval_sub,eval_mul,eval_mul,eval_pow,hx,res,mul_right_comm,div_mul_cancel₀ _ hn]
    ring
  exact g.interpolate (by omega) (h u g.root g.deriv_ne) (h v g.rotate.root g.rotate.deriv_ne)
    (h w g.rotate.rotate.root g.rotate.rotate.deriv_ne)

theorem mass (p : LowProduct F V D) (g : Roots F u v w) :
    res F V u*D.eval u + res F V v*D.eval v + res F V w*D.eval w = 0 := by
  obtain ⟨R,G,hr,he⟩ := p.data
  have hh := coeff_eq_zero_of_natDegree_lt (show R.natDegree < 2 by omega)
  have hi (x y : K) : ((X-C x)*(X-C y)).coeff 2 = 1 := by
    have hb := ((monic_X_sub_C x).mul (monic_X_sub_C y)).coeff_natDegree
    rwa [natDegree_mul (monic_X_sub_C x).ne_zero (monic_X_sub_C y).ne_zero,
      natDegree_X_sub_C,natDegree_X_sub_C] at hb
  rwa [expand g hr he,parts,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    hi,hi,hi,mul_one,mul_one,mul_one] at hh

theorem equation (p : LowProduct F V D) (g : Roots F u v w) :
    ((V /ₘ F).eval u * D.eval u + res F V u*(derivative D).eval u)*((u-v)*(u-w)) +
    res F V v*(D.eval u-D.eval v)*(u-w)+res F V w*(D.eval u-D.eval w)*(u-v) = 0 := by
  obtain ⟨R,G,hr,he⟩ := p.data
  have hb := expand g hr he
  have hq := g.gradient (show R = 0*F+parts u v w (res F V u*D.eval u)
    (res F V v*D.eval v) (res F V w*D.eval w) by simpa using hb)
  have hd : (derivative R).eval u =
      (derivative D).eval u * V.eval u + D.eval u * (derivative V).eval u := by
    simp [he,derivative_mul,derivative_pow,g.root]
  have hh : V.eval u = res F V u*((u-v)*(u-w)) := by
    rw [← g.deriv,res,div_mul_cancel₀ _ g.deriv_ne]
  rw [hd,g.gradient (g.expansion V),hh,eval_zero] at hq
  linear_combination hq

end LowProduct

/-- Three distinct poles, the first two having the same label. -/
structure Pencil (F V B D : K[X]) (u v w h l m : K) : Prop where
  roots : Roots F u v w
  quartic : V.natDegree = 4
  small : B.natDegree ≤ 2
  product : LowProduct F V D
  unit : h ≠ 0
  left : Point F V B h u l
  middle : Point F V B h v l
  last : Point F V B h w m

end J2.Eightfold
