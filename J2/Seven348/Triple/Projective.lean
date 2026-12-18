module

public import J2.Seven348.Triple.Dynamics
public import J2.Good.Polynomial

/-! # Linear weights for projectivizing the two free polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {z g h k u w a b d e : K}
    {M D B T U : K[X]} {y i j l v t r p q ξ : ResidueField A}
    {N S Y W Z : Polynomial (ResidueField A)}

theorem projective_pair [IsAlgClosed K] (A : ValuationSubring K)
    (hu : u ≠ 0) (p q : Polynomial K) :
    ∃ (d : K) (e : ResidueField A) (P Q : Polynomial (ResidueField A)),
      d ≠ 0 ∧ Red A (d*u) e ∧ RedPoly A (C d*p) P ∧ RedPoly A (C d*q) Q ∧
        (e ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0) := by
  let I := Option (Fin (p.natDegree+1) ⊕ Fin (q.natDegree+1))
  let x : I → K := fun i => match i with
    | none => u
    | some (.inl j) => p.coeff j.val
    | some (.inr j) => q.coeff j.val
  let w : I → ℕ := fun _ => 1
  have hw (i : I) : 0 < w i := Nat.succ_pos _
  obtain ⟨d,hd,hm,i,hi⟩ := weighted A x w hw ⟨none,hu⟩
  have h₀ : u*d ∈ A := by simpa [x,w] using hm none
  let e : A := ⟨u*d,h₀⟩
  obtain ⟨U,hU⟩ := lift_multiple (A := A) (p := p) (d := d)
    (fun j hj => by simpa [x,w] using hm (some (.inl ⟨j,Nat.lt_succ_of_le hj⟩)))
  obtain ⟨V,hV⟩ := lift_multiple (A := A) (p := q) (d := d)
    (fun j hj => by simpa [x,w] using hm (some (.inr ⟨j,Nat.lt_succ_of_le hj⟩)))
  refine ⟨d,residue A e,U.map (residue A),V.map (residue A),hd,⟨e,mul_comm ..,rfl⟩,
    ⟨U,hU,rfl⟩,⟨V,hV,rfl⟩,?_⟩
  rcases i with _|j
  · left
    have h₁ : e = 1 := Subtype.ext (by change u*d = 1; simpa [x,w] using hi)
    rw [h₁,map_one]
    exact one_ne_zero
  cases j with
  | inl j => exact Or.inr (Or.inl (survives (residue A) hU (i := j.val)
      (by simpa [x,w] using hi)))
  | inr j => exact Or.inr (Or.inr (survives (residue A) hV (i := j.val) (by simpa [x,w] using hi)))



theorem twoFactor_red (h : RedPoly A T S) (g : RedPoly A M N) (w : RedPoly A U W) :
    RedPoly A (GD.twoFactor 2 9 1 T M U) (GD.twoFactor 2 9 1 S N W) := by
  unfold GD.twoFactor
  exact (((((RedPoly.nat A 2).mul h).mul g).mul w.deriv).sub
    ((((RedPoly.nat A 9).mul h.deriv).mul g).mul w)).sub
    ((((RedPoly.nat A 1).mul h).mul g.deriv).mul w)

theorem velocity_scale (D : K[X]) (z g a d : K) :
    velocity (C d*D) z g a = d*velocity D z g a := by
  rw [velocity,velocity,derivative_C_mul,eval_mul,eval_C,eval_mul,eval_C]
  ring

theorem bend_scale (D : K[X]) (z g h a b d : K) :
    bend (C d*D) z g h a b = d*bend D z g h a b := by
  rw [bend,bend,taylor_mul,taylor_C,coeff_C_mul,derivative_C_mul,eval_mul,eval_C,eval_mul,eval_C]
  ring

theorem Dynamics.scale (f : Dynamics M D B z g h k u w a b) (d e : K) :
    Dynamics M (C d*D) (C (d*e)*B) z g h (e*k) (d*u) w (d*a) b := by
  refine ⟨f.g₀,?_,?_,f.h₀,?_,?_⟩
  · rw [velocity_scale,eval_mul,eval_C]
    linear_combination d*f.g₁
  · rw [velocity_scale,eval_mul,eval_C]
    linear_combination d*e*f.g₅
  · rw [bend_scale,velocity_scale,eval_mul,eval_C]
    linear_combination d*f.h₁
  rw [bend_scale,velocity_scale,eval_mul,eval_C]
  linear_combination d*e*f.h₅

end J2.Seven348.Triple
