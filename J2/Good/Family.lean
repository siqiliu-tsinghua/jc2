module

public import J2.Good.Polynomial
public import J2.GD.Positive.Theta

/-! # Weighted projective specialization of a finite family of polynomials -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {P : Polynomial (ResidueField A)} {a : K} {f : Polynomial K}

theorem weighted_family [IsAlgClosed K] (A : ValuationSubring K)
    {ι : Type*} [Fintype ι] (f : ι → Polynomial K) (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hne : ∃ i, f i ≠ 0) :
    ∃ (v : K) (F : ι → Polynomial (ResidueField A)), v ≠ 0 ∧
      (∀ i, RedPoly A (C (v^w i)*f i) (F i)) ∧ ∃ i, F i ≠ 0 := by
  let I := Σ i, Fin ((f i).natDegree+1)
  let x (j : I) := (f j.1).coeff j.2.val
  have hx : ∃ j, x j ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨⟨i,⟨_,Nat.lt_succ_self _⟩⟩,leadingCoeff_ne_zero.mpr hi⟩
  obtain ⟨v,hv,h,⟨i,j⟩,hj⟩ := weighted A x (fun i => w i.1) (fun i => hw i.1) hx
  have hu (k : ι) : ∃ U, Polynomial.map A.subtype U = C (v^w k)*f k := by
    apply lift_multiple
    intro j hj
    exact h ⟨k,⟨j,Nat.lt_succ_of_le hj⟩⟩
  choose U hU using hu
  exact ⟨v,fun i => (U i).map (residue A),hv,fun i => ⟨U i,hU i,rfl⟩,
    i,survives _ (hU i) (i := j.val) hj⟩

theorem RedPoly.of_const (h : RedPoly A (C a) P) :
    Red A a (P.coeff 0) ∧ P = C (P.coeff 0) := by
  refine ⟨by simpa using h.coeff 0,?_⟩
  exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h.degree (by simp)))

theorem RedPoly.neg (h : RedPoly A f P) : RedPoly A (-f) (-P) := by
  obtain ⟨U,rfl,rfl⟩ := h
  exact ⟨-U,Polynomial.map_neg _,Polynomial.map_neg _⟩

theorem RedPoly.theta {g : K[X]} {Q : Polynomial (ResidueField A)}
    (h : RedPoly A f P) (hg : RedPoly A g Q) (m n : ℕ) :
    RedPoly A (GD.theta m n f g) (GD.theta m n P Q) := by
  rw [GD.theta_eq,GD.theta_eq]
  exact (var A).mul ((((nat A m).mul hg).mul h.deriv).sub (((nat A n).mul h).mul hg.deriv))

theorem RedPoly.comp {g : K[X]} {Q : Polynomial (ResidueField A)}
    (h : RedPoly A f P) (hg : RedPoly A g Q) : RedPoly A (f.comp g) (P.comp Q) := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := hg
  exact ⟨U.comp V,map_comp ..,map_comp ..⟩

theorem RedPoly.dilate {b : ResidueField A} (h : RedPoly A f P) (ha : Red A a b) :
    RedPoly A (Good.dilate a f) (Good.dilate b P) :=
  h.comp (ha.const.mul (var A))

end J2.Good
