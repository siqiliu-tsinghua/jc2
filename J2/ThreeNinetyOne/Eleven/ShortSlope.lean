module

public import J2.ThreeNinetyOne.Eleven.ShortTwin

/-! # An integral differential equation for the rescaled inner root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

/-- Invert a series with constant term one, only up to the specified order. -/
theorem integral_cancel (hg : RedPoly O g G) (h₀ : g.coeff 0 = 1)
    (hh : RedPoly O h H) (he : Agree n (f*g) h) (hi : i < n) : f.coeff i ∈ O := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hu := (hh.coeff i).mem
    rw [← he.coeff hi,coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map,Finset.sum_range_succ]
      at hu
    change (∑ j ∈ Finset.range i, f.coeff j*g.coeff (i-j))+f.coeff i*g.coeff (i-i) ∈ O at hu
    rw [Nat.sub_self,h₀,mul_one] at hu
    have hs : ∑ j ∈ Finset.range i, f.coeff j*g.coeff (i-j) ∈ O := by
      apply sum_mem
      intro j hj
      have hl := Finset.mem_range.mp hj
      exact mul_mem (ih j hl (by omega)) (hg.coeff _).mem
    exact (O.add_mem_cancel_left hs).mp hu

def drift (β : K) (w : K[X]) : K[X] :=
  4 * (L β*GD.radial w) - C β * (X*w)

theorem drift_coeff (β : K) (w : K[X]) (i : ℕ) :
    (drift β w).coeff (i+1) = 4*(i+1:K)*w.coeff (i+1)+β*(4*(i:K)-1)*w.coeff i := by
  unfold drift
  rw [coeff_sub,show (4:K[X]) = ((4:ℕ):K[X]) by norm_num,coeff_natCast_mul,Good.linear,
    add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul,coeff_X_mul,
    radial_coeff,radial_coeff]
  push_cast
  ring

theorem drift_agree (he : Agree n (w^4) (L β*N)) :
    Agree n (C (7:K)⁻¹*drift β w*w^3)
      (L β^2*(X*(C (7:K)⁻¹*derivative N))) := by
  have hh := (Agree.refl (C (7:K)⁻¹)).mul
    (((Agree.refl (L β)).mul he.radial).sub ((Agree.refl (C β*X)).mul he))
  simp only [drift,GD.radial,Good.linear,derivative_pow,derivative_mul,derivative_add,
    derivative_one,derivative_X,derivative_C,C_eq_natCast] at hh ⊢
  convert hh using 1 <;> norm_num <;> ring

/-- A first order equation for the inner root, modulo the ideal (7). -/
theorem drift_small (hw : RedPoly O w W) (hu : w.coeff 0 = 1)
    (hb : Red O β 1) (hp : RedPoly O (C (7:K)⁻¹*derivative N) P)
    (he : Agree n (w^4) (L β*N)) (hi : i+1 < n) :
    (7:K)⁻¹*(4*(i+1:K)*w.coeff (i+1)+β*(4*(i:K)-1)*w.coeff i) ∈ O := by
  have hl := (RedPoly.one O).add (hb.const.mul (RedPoly.var O))
  have hh := integral_cancel (hw.pow 3) (by rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hu,one_pow])
    ((hl.pow 2).mul ((RedPoly.var O).mul hp)) (drift_agree he) hi
  rwa [coeff_C_mul,drift_coeff] at hh

end Short

end J2.ThreeNinetyOne.Eleven
