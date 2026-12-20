module

public import J2.Eightfold.Partial

/-! # First variation at a pole of a quartic numerator -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K}

structure Point (F V B : K[X]) (h u l : K) : Prop where
  label : l^2-l+1 = 0
  nonzero : V.eval u ≠ 0
  square : V.eval u^2 = h*(1-3*l)*(derivative F).eval u
  value : B.eval u = l*V.eval u^2
  change : 6*(derivative F).eval u*(derivative B).eval u +
      (2-10*l)*(derivative F).eval u*V.eval u*(derivative V).eval u =
    (1+l)*(derivative (derivative F)).eval u*V.eval u^2

def tagShift (l m e : K) : Prop := (2-10*l)*(1-3*l)*e = 42*(2*m-2*l)

namespace Point

omit [CharZero K] in
theorem height (p : Point F V B h u l) :
    B.eval u = h*(3-2*l)*(derivative F).eval u := by
  rw [p.value,p.square]
  linear_combination -3*h*(derivative F).eval u*p.label

omit [CharZero K] in
theorem residue (p : Point F V B h u l) : res F V u ^ 2 * (derivative F).eval u = h*(1-3*l) := by
  have hn : (derivative F).eval u ≠ 0 := by
    intro he
    exact pow_ne_zero 2 p.nonzero (p.square.trans (by rw [he,mul_zero]))
  unfold res
  field_simp
  linear_combination p.square

omit [CharZero K] in
theorem nz (p : Point F V B h u l) : res F V u ≠ 0 := by
  have hn : (derivative F).eval u ≠ 0 := by
    intro he
    exact pow_ne_zero 2 p.nonzero (p.square.trans (by rw [he,mul_zero]))
  exact div_ne_zero p.nonzero hn

theorem unit (p : Point F V B h u l) : (2-10*l)*(1-3*l) ≠ 0 := by
  apply mul_ne_zero
  · intro he
    have : (84:K) = 0 := by linear_combination 100*p.label + (10*l-8)*he
    exact (by norm_num : (84:K) ≠ 0) this
  · intro he
    have : (7:K) = 0 := by linear_combination 9*p.label + (3*l-2)*he
    exact (by norm_num : (7:K) ≠ 0) this

omit [CharZero K] in
private theorem balance (p : Point F V B h u l) (g : Roots F u v w) (hh : h ≠ 0)
    (q : Point F V B h v m) (r : Point F V B h w n) (hb : B.natDegree ≤ 2) :
    (2-10*l)*(1-3*l)*((V /ₘ F).eval u*((u-v)*(u-w)) +
      res F V v*(u-w)+res F V w*(u-v)) =
      6*res F V u*((2*m-2*l)*(u-w)+(2*n-2*l)*(u-v)) := by
  have hd := g.gradient (g.interpolate hb p.height q.height r.height |> fun he =>
    show B = 0*F+parts u v w (h*(3-2*l)) (h*(3-2*m)) (h*(3-2*n)) from by simpa using he)
  have hd' := g.gradient (g.expansion V)
  have he := p.change
  rw [p.square,g.second] at he
  have hx : 6*(derivative B).eval u + (2-10*l)*V.eval u*(derivative V).eval u =
      (1+l)*(2*((u-v)+(u-w)))*(h*(1-3*l)) := by
    apply mul_left_cancel₀ g.deriv_ne
    linear_combination he
  have hs : res F V u * V.eval u = h*(1-3*l) := by
    rw [res,div_mul_eq_mul_div,← sq,p.square,mul_div_cancel_right₀ _ g.deriv_ne]
  have hi := congrArg (fun x => res F V u*x) hx
  rw [show res F V u*(6*(derivative B).eval u+(2-10*l)*V.eval u*(derivative V).eval u) =
    res F V u*6*(derivative B).eval u+(2-10*l)*(res F V u*V.eval u)*(derivative V).eval u
    by ring,hs,hd,hd',eval_zero] at hi
  apply mul_left_cancel₀ hh
  linear_combination hi - 36*h*res F V u*((u-v)+(u-w))*p.label

theorem slope (p : Point F V B h u l) (g : Roots F u v w) (hh : h ≠ 0)
    (q : Point F V B h v m) (r : Point F V B h w n) (hb : B.natDegree ≤ 2)
    (he : tagShift l m e) (hf : tagShift l n f) :
    7*(V /ₘ F).eval u*((u-v)*(u-w)) =
      (e*res F V u-7*res F V v)*(u-w)+(f*res F V u-7*res F V w)*(u-v) := by
  apply mul_left_cancel₀ p.unit
  unfold tagShift at he hf
  linear_combination 7*p.balance g hh q r hb - res F V u*(u-w)*he - res F V u*(u-v)*hf

end Point

end J2.Eightfold
