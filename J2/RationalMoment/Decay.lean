module

public import J2.RationalMoment.Linear
public import J2.RationalMoment.Direction

/-! # Exterior degree bounds for the first four rational moments -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z : K} {w : Weight}
    {k l i j m n : ℕ} {L : ℤ}

namespace OuterFifteen

/-- The numerator has degree at most fifteen above the clearing factor.
Ten of those degrees belong to the leading row of the column. -/
def ExteriorTest (P Q : Plane K) (j : ℕ) : Prop :=
  ∃ G : Plane K, MonicY G j ∧ ∀ {A R}, Fraction P (G*Q) 30 A R →
    slice R 29 ≠ 0 → (slice R 29).natDegree ≤ A.natDegree+15

theorem diagonal (h : OuterFifteen P Q f J) (hp : CornerBound (dir 1 1) P 10 30)
    (hj : j ≤ 3) : ExteriorTest P Q j := by
  obtain ⟨G,hm,hb,ht⟩ := h.test hp hj
  refine ⟨G,hm,?_⟩
  intro A R g hr
  have h₁ : (slice P 30).coeff 10 ≠ 0 := by
    rw [slice_coeff]; exact MvPolynomial.mem_support_iff.mp h.vertex
  have h₂ : (slice R 29).coeff (slice R 29).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hs : Source P Q 10 15 4 := h.source
  have hw : Bound (dir 1 1) P 40 := by simpa [CornerBound,wt_idx] using hp
  obtain ⟨z,k,w,hu,he⟩ := g.test_pole h.height (by decide) hw (by decide) (by decide) h₁
    (along_degree le_rfl _) h₂ hs (by decide) (by decide) (by decide) hb
  have hv := ht z k w hu
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem ExteriorTest.undo {p : Polynomial K}
    (h : ExteriorTest (subst (x K) (moveY p) P) (subst (x K) (moveY p) Q) j) :
    ExteriorTest P Q j := by
  obtain ⟨G,hm,ht⟩ := h
  refine ⟨subst (x K) (moveY (-p)) G,
    ⟨hm.bound.subst (bound_x _ _) (bound_moveY _),(hm.bound.slice_moveY _).trans hm.top⟩,?_⟩
  intro A R g hr
  have hv := g.move p
  rw [map_mul,subst_subst,subst_x,show subst (x K) (moveY p) (moveY (-p)) = y K by
    rw [moveY,moveY,map_sub,subst_y,subst_along,map_neg]; ring,subst_id] at hv
  have hh : Bound (axis 1) R 29 := g.low.mono (by decide)
  have he := hh.slice_moveY p
  exact he ▸ ht hv (he.trans_ne hr)

theorem lower (h : OuterFifteen P Q f J) (hl : 1 ≤ l)
    (hp : CornerBound (dir 1 l) P 10 30) (hj : j ≤ 3) : ExteriorTest P Q j := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base => exact h.diagonal (by simpa using hp) hj
  | succ l hl ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by simp; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    suffices hU : CornerBound (dir 1 l) (subst (x K) (shiftY (l+1) z) P) 10 30 by
      have hv := ih hh hU
      rw [show shiftY (l+1) z = moveY (-(C z*X^(l+1))) by simp [shiftY,moveY]] at hv
      exact hv.undo
    refine advance_corner hb hm (by decide) (by simp) (by simp) (by simp) ?_
    intro u t hu ht h₁
    refine hh.pure ?_ ?_ h₁
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_succ,mul_one]
    have : (1:ℤ) ≤ l := by omega
    nlinarith

omit [CharZero K] [IsAlgClosed K] in
theorem ExteriorTest.degree {A : Polynomial K} (h : ExteriorTest P Q j)
    (hs : Below P Q 30 j) (g : Fraction P (y K^j*Q) 30 A R) (hr : slice R 29 ≠ 0) :
    (slice R 29).natDegree ≤ A.natDegree+15 := by
  obtain ⟨G,hm,ht⟩ := h
  obtain ⟨B,S,hB,t,he⟩ := Below.replace hs g hm.bound
  rw [hm.top,one_mul] at he
  have hn := mul_ne_zero hB hr
  have hu := ht t (he.trans_ne hn)
  rw [he,natDegree_mul hB hr] at hu
  have := natDegree_mul_le (p := A) (q := B)
  omega

end OuterFifteen

end J2.Poles
