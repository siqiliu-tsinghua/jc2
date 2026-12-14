module

public import J2.Residue.Multiplier
public import J2.Residue.Regular

/-! # Transport of local residues with a polynomial translation -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {r s c k a : ℕ}

/-- The accumulated translation can be chosen to depend only on the first
coordinate, including when shifts must be traversed backwards. -/
def Drift (P Q U V : Plane K) : Prop :=
  ∃ (α : K) (F : Polynomial K), Carry P Q U V α (along F)

theorem Drift.refl (P Q : Plane K) : Drift P Q P Q := by
  refine ⟨0,0,?_⟩
  intro G m N i v _ h
  simpa using h

theorem Drift.push (h : Drift P Q U V) (ha : 0 < a) (z : K) :
    Drift P Q (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V) := by
  obtain ⟨α,F,h⟩ := h
  obtain ⟨β,G,he⟩ : ∃ (β : K) (G : Polynomial K),
      shiftY a z+C α*x K+x K^2*along F = y K+C β*x K+x K^2*along G := by
    rcases (show 1 ≤ a from ha).eq_or_lt with h₁|h₂
    · exact ⟨z+α,F,by rw [shiftY,← h₁,pow_one,map_add]; ring⟩
    refine ⟨α,F+Polynomial.C z*Polynomial.X^(a-2),?_⟩
    rw [shiftY,show x K^a = x K^(a-2)*x K^2 by rw [← pow_add,Nat.sub_add_cancel h₂]]
    simp only [map_add,map_mul,map_pow,along_C,along_X]
    ring
  refine ⟨β,G,?_⟩
  intro W m N i v hm hv
  have hw := (h hm hv).shift hm ha z
  rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
    map_mul,map_pow,subst_x,subst_along,he] at hw
  exact hw

theorem Drift.pull (h : Drift P Q U V) (ha : 1 < a) (z : K) :
    Drift (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) U V := by
  obtain ⟨α,F,h⟩ := h
  refine ⟨α,F-Polynomial.C z*Polynomial.X^(a-2),?_⟩
  intro W m N i v hm hv
  have hw := hv.shift hm (by omega : 0 < a) (-z)
  have he : subst (x K) (shiftY a (-z)) (shiftY a z) = y K := by simp [shiftY]
  rw [subst_subst,subst_x,he,subst_id,map_mul,subst_subst,subst_x,he,subst_id] at hw
  have hh := h hm hw
  have ht : subst (x K) (y K+C α*x K+x K^2*along F) (shiftY a (-z)) =
      y K+C α*x K+x K^2*along (F-Polynomial.C z*Polynomial.X^(a-2)) := by
    simp only [shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,map_neg,
      map_sub,along_C,along_X]
    rw [show x K^a = x K^(a-2)*x K^2 by rw [← pow_add,Nat.sub_add_cancel ha]]
    ring
  rwa [subst_subst,subst_x,ht] at hh

theorem _root_.J2.Shifts.drift (path : Shifts r s c k P Q U V) : Drift P Q U V := by
  induction path with
  | refl => exact .refl _ _
  | push _ t _ _ _ ih => exact ih.push t.ap _

end J2.Residue
