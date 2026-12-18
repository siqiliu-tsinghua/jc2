module

public import J2.RatioMoment.Balance
public import J2.Residue.Half

/-! # Switched rational moments at a single heavy horizontal root -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

omit [IsAlgClosed K] in
/-- All positive denominator powers can share b single normalization of the face. -/
theorem right_series (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) Q (↑(s*B:ℕ))) :
    ∃ (U V : Plane K) (J : K), Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      ∀ {n p e : ℕ}, 0 < n*(s*B) → p*(r*D)+u = n*(s*D)+e →
        Series (Q^n) (P^p) (V^n) (U^p) (n*(s*B)) u v e := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  refine ⟨_,_,_,hf,powers_series hp h.leading_right.bound h.leading_left.bound h.edge.pos
    hb ha ?_⟩
  intro n
  rw [slice_border,map_pow,hf.second,← show (((GD.unitLeading (col H))^s)^n).natDegree =
      n*(s*B) by rw [natDegree_pow,natDegree_pow,hf.degree],coeff_natDegree]
  exact ((hf.monic.pow s).pow n).leadingCoeff

theorem right_only (h : Horizontal P Q T r s A B) (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hz : Below (Q^n) (P^p) (n*(s*B)) j)
    (ht : Series (Q^n) (P^p) V U (n*(s*B)) u v e)
    (hv : 0 < v) (hi : i < N) (he : (e+u*j)*B < i*B+v*((j+1)*M))
    (hc : ∀ {D W}, Piece V (y K^j*U) D W (n*(s*B)) N → X^i ∣ slice W (n*(s*B)-1)) :
    NullResidue (Q^n) (y K^j*P^p) (n*(s*B)) := by
  exact only_of_orders h h.minimal.keller.swap h.data.right h.data.right_pos
    (h.minimal.horizontal_right h.right).bound h.right_orders ha hs hM hp hn hz ht hv hi he hc

end J2.RatioMoment
