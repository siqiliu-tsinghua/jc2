module

public import J2.Residue.Multiplier
public import J2.Residue.PowerEquality

/-! # Carrying a polynomial multiplier on powers of both rows -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {r s c k a b m : ℕ}

/-- One translation works simultaneously for every pair of exponents. -/
theorem Shifts.carry_powers (path : Shifts r s c k P Q U V) :
    ∃ α T, ∀ p q : ℕ, Carry (P^p) (Q^q) (U^p) (V^q) α T := by
  induction path with
  | refl =>
    refine ⟨0,0,?_⟩
    intro p q G m N i v _ h
    simpa using h
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨β,L,he⟩ : ∃ β L, shiftY a z+C α*x K+x K^2*S = y K+C β*x K+x K^2*L := by
      rcases (show 1 ≤ a from t.ap).eq_or_lt with ha|ha
      · exact ⟨z+α,S,by rw [shiftY,← ha,pow_one,map_add]; ring⟩
      exact ⟨α,S+C z*x K^(a-2),by
        rw [shiftY,show x K^a = x K^(a-2)*x K^2 by rw [← pow_add,Nat.sub_add_cancel ha]]
        ring⟩
    refine ⟨β,L,?_⟩
    intro p q G m N i v hm hv
    have hw := (h p q hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,map_pow,subst_x,he] at hw
    simpa only [map_pow] using hw

theorem Bound.inward_power (h : Bound (inward a b) P (-((a:ℤ)*m))) (p : ℕ) :
    Bound (inward a b) (P^p) (-((a:ℤ)*↑(p*m:ℕ))) := by
  apply (h.pow p).mono
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Bound.initial_power (h : Bound (inward a b) P (-((a:ℤ)*m))) (p : ℕ) :
    initialCol (P^p) a b (p*m) = initialCol P a b m ^ p := by
  rw [initialCol,initialCol,Nat.cast_mul,
    show -((a:ℤ)*(p*m)) = (p:ℤ)*(-((a:ℤ)*m)) by ring,h.reindex_pow,map_pow]

end J2
