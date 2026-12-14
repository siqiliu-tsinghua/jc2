module

public import J2.GD.Reflection
public import J2.GD.Jet.Theta
public import J2.ClockReduction.Input

/-! # Normalized ninefold corner and the reversed constant bracket -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD ClockReduction

open scoped Classical

variable {K : Type*} [Field K] {f g u P Q : Polynomial K} {L : K}
    {i j k n : ℕ}

structure Corner (f g : Polynomial K) (L : K) : Prop where
  first : f.natDegree ≤ 9
  second : g.natDegree ≤ 13
  left : f.eval 0 = 1
  right : g.eval 0 = 1
  nz : L ≠ 0
  eqn : theta 3 2 f g = C L*X^22

theorem Corner.jet [CharZero K] (h : Corner f g L) : Jet 3 2 22 f g := by
  rw [jet_iff (by decide) h.left h.right,h.eqn]
  exact dvd_mul_left _ _

structure Pair (P Q : Polynomial K) (L : K) : Prop where
  first : P.natDegree = 9
  second : Q.natDegree = 13
  left : P.Monic
  right : Q.Monic
  nz : L ≠ 0
  eqn : P*Q-3*GD.radial P*Q+2*P*GD.radial Q = C L

theorem Corner.pair (h : Corner f g L) :
    ∃ P Q, Pair P Q L ∧ P.reverse = f ∧ Q.reverse = g := by
  obtain ⟨hp,hd,hf⟩ := reflected_monic h.left h.first
  obtain ⟨hq,he,hg⟩ := reflected_monic h.right h.second
  refine ⟨_,_,⟨hd,he,hp,hq,h.nz,?_⟩,hf,hg⟩
  have hh := congrArg (reflect 22) h.eqn
  rw [theta,reflect_sub,← map_natCast C,← map_natCast C,reflect_C_mul,reflect_C_mul,
    show (22:ℕ) = 9+13 by decide,
    reflect_mul _ _ ((radial_le _).trans h.first) h.second,
    reflect_mul _ _ h.first ((radial_le _).trans h.second),
    reflect_radial h.first,reflect_radial h.second,map_natCast,map_natCast,
    reflect_C_mul,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,mul_one] at hh
  norm_num [revAt] at hh
  linear_combination hh

end J2.Ninefold
