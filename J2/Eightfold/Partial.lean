module

public import J2.Univariate.Transform

/-! # Three simple poles of a rational function -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K}

structure Roots (F : K[X]) (u v w : K) : Prop where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  prod : F = (X-C u)*((X-C v)*(X-C w))
  monic : F.Monic
  degree : F.natDegree = 3

def parts (u v w a b c : K) : K[X] :=
  C a*((X-C v)*(X-C w)) + C b*((X-C w)*(X-C u)) + C c*((X-C u)*(X-C v))

def res (F V : K[X]) (u : K) : K := V.eval u / (derivative F).eval u

omit [CharZero K] in
theorem parts_degree (u v w a b c : K) : (parts u v w a b c).natDegree ≤ 2 := by
  have h (a v w : K) : (C a*((X-C v)*(X-C w))).natDegree ≤ 2 := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le.trans (by simp)
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h ..) (h ..)) (h ..)

namespace Roots

omit [CharZero K]

theorem rotate (g : Roots F u v w) : Roots F v w u :=
  ⟨g.vw,g.uv.symm,g.uw.symm,by rw [g.prod]; ring,g.monic,g.degree⟩

theorem root (g : Roots F u v w) : F.eval u = 0 := by simp [g.prod]

theorem deriv (g : Roots F u v w) : (derivative F).eval u = (u-v)*(u-w) := by
  simp [g.prod,derivative_mul]

theorem deriv_ne (g : Roots F u v w) : (derivative F).eval u ≠ 0 := by
  rw [g.deriv]
  exact mul_ne_zero (sub_ne_zero.mpr g.uv) (sub_ne_zero.mpr g.uw)

theorem second (g : Roots F u v w) :
    (derivative (derivative F)).eval u = 2*((u-v)+(u-w)) := by
  simp [g.prod,derivative_mul]
  ring

theorem interpolate (g : Roots F u v w) (hd : G.natDegree ≤ 2)
    (hu : G.eval u = a*(derivative F).eval u)
    (hv : G.eval v = b*(derivative F).eval v)
    (hw : G.eval w = c*(derivative F).eval w) :
    G = parts u v w a b c := by
  classical
  let s : Finset K := {u,v,w}
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : s => i.val) Subtype.val_injective
  · rintro ⟨i,hi⟩
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp [hu,parts,g.deriv]
    · simp [hv,parts,g.rotate.deriv]
    · simp [hw,parts,g.rotate.rotate.deriv]
  · have hs : Fintype.card s = 3 := by simp [s,g.uv,g.uw,g.vw]
    rw [hs]
    exact lt_of_le_of_lt (natDegree_sub_le_of_le hd (parts_degree ..)) (by decide)

theorem expansion (g : Roots F u v w) (V : K[X]) :
    V = (V /ₘ F)*F + parts u v w (res F V u) (res F V v) (res F V w) := by
  have hh : (V %ₘ F).natDegree ≤ 2 := by
    have hn : F ≠ 1 := fun e => by have := g.degree; rw [e,natDegree_one] at this; contradiction
    have := natDegree_modByMonic_lt V g.monic hn
    rw [g.degree] at this
    omega
  have h (u : K) (he : F.eval u = 0) (hn : (derivative F).eval u ≠ 0) :
      (V %ₘ F).eval u = res F V u*(derivative F).eval u := by
    rw [res,div_mul_cancel₀ _ hn]
    simpa only [eval_add,eval_mul,he,zero_mul,add_zero] using congrArg (eval u) (modByMonic_add_div V F)
  rw [← g.interpolate hh (h u g.root g.deriv_ne) (h v g.rotate.root g.rotate.deriv_ne)
    (h w g.rotate.rotate.root g.rotate.rotate.deriv_ne),mul_comm,add_comm,modByMonic_add_div]

theorem gradient (g : Roots F u v w) {U : K[X]}
    (he : V = U*F + parts u v w a b c) :
    (derivative V).eval u = U.eval u*((u-v)*(u-w)) + a*((u-v)+(u-w)) + b*(u-w)+c*(u-v) := by
  rw [he,derivative_add,derivative_mul,eval_add,eval_add,eval_mul,eval_mul,g.root,g.deriv]
  simp [parts,derivative_mul]
  ring

end Roots

end J2.Eightfold
