module

public import J2.Twenty345.Variation.Global

/-! # The exceptional twelfth degree in the first-order equation -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors
open ClockReduction TwoFiftyFive.Triple

def high {D : Type*} [CommRing D] (F L G : D[X]) := (L*G^2) /ₘ F

omit [CharZero K] [IsAlgClosed K] in
private theorem quotient (h : bracket F 1 L G = C u) (he : H + F*B = L*G^2) :
    5*(F^3*L)*derivative B-3*derivative (F^3*L)*B =
      F*((14*derivative F*L+3*F*derivative L)*H - 5*F*L*derivative H-2*C u*L*G) := by
  have hd := congrArg derivative he
  norm_num [bracket,derivative_mul,derivative_pow,map_ofNat] at h hd ⊢
  linear_combination 5*F^2*L*hd - F*(14*derivative F*L+3*F*derivative L)*he - 2*F*L*G*h

omit [CharZero K] [IsAlgClosed K] in
theorem exceptional (h : Link f s m u c A L v) :
    let q := part s id m
    let W := high (q 3) (q 1) (q 0)
    W.natDegree = 12 ∧ (theta 3 5 f W).natDegree ≤ 20 := by
  intro q W
  have hd : (q 3).natDegree = 5 := (part_degree ..).trans h.shape.triples
  have hl : (q 1).natDegree = 5 := (part_degree ..).trans h.shape.singles
  have hg : (q 0).natDegree = 6 := (part_degree ..).trans h.shape.extra
  have hm : (q 3).Monic := part_monic ..
  have hm₁ : (q 1).Monic := part_monic ..
  have hm₀ : (q 0).Monic := part_monic ..
  constructor
  · unfold W high
    rw [natDegree_divByMonic _ hm,natDegree_mul hm₁.ne_zero
      (pow_ne_zero _ hm₀.ne_zero),natDegree_pow,hd,hl,hg]
  have hc : bracket (q 3) 1 (q 1) (q 0) = C u := by
    have he := h.equation
    dsimp only at he
    rwa [Column.empty h.shape] at he
  let D := (q 1*(q 0)^2) %ₘ q 3
  have hD : D.natDegree ≤ 4 := by
    have hx : q 3 ≠ 1 := fun hh => by rw [hh,natDegree_one] at hd;contradiction
    have := natDegree_modByMonic_lt (q 1*(q 0)^2) hm hx
    rw [hd] at this;unfold D;omega
  have he : f = (q 3)^3*q 1 := by rw [h.split h.shape,← h.triples]
  have hq := quotient (B := W) (H := D) hc (modByMonic_add_div _ _)
  rw [← he] at hq
  rw [theta_eq]
  have hu : X*((↑(3:ℕ):K[X])*W*derivative f-(↑(5:ℕ):K[X])*f*derivative W) =
      -(X*(5*f*derivative W-3*derivative f*W)) := by norm_num;ring
  rw [hu,natDegree_neg,hq]
  have h₁ := natDegree_derivative_le (q 1)
  have h₃ := natDegree_derivative_le (q 3)
  have h₀ := natDegree_derivative_le D
  have hN : ((14:K[X])*derivative (q 3)*q 1+3*q 3*derivative (q 1)).natDegree ≤ 9 := by
    refine (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans
      ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)) (natDegree_mul_le.trans
      ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)))
    all_goals simp only [natDegree_ofNat]; omega
  have hM : ((5:K[X])*q 3*q 1*derivative D).natDegree ≤ 13 := by
    refine natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans ?_)
    simp only [natDegree_ofNat];omega
  have hL : ((2:K[X])*C u*q 1*q 0).natDegree ≤ 11 := by
    exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl).trans (by simp [hg,hl]))
  exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X.le)
    (natDegree_mul_le.trans (Nat.add_le_add hd.le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans
        (Nat.add_le_add hN hD)) hM)) (hL.trans (by decide))))))).trans (by decide))

end J2.Twenty345.Variation
