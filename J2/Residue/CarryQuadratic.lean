module

public import J2.Residue.CarryPowers

/-! # Quadratic terms of a simultaneous translation -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {r s c k : ℕ}

/-- Separate the first two integral shifts before choosing a multiplier. -/
theorem Shifts.quadratic_carry (path : Shifts r s c k P Q U V) :
    ∃ α β T, ∀ p q : ℕ, Carry (P^p) (Q^q) (U^p) (V^q) α (C β+x K*T) := by
  induction path with
  | refl =>
    refine ⟨0,0,0,?_⟩
    intro p q G m N i v _ h
    simpa using h
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,β,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨u,v,L,he⟩ : ∃ u v L,
        shiftY a z+C α*x K+x K^2*(C β+x K*S) = y K+C u*x K+x K^2*(C v+x K*L) := by
      have ha := t.ap
      by_cases h₁ : a = 1
      · exact ⟨z+α,β,S,by rw [shiftY,h₁,pow_one,map_add]; ring⟩
      by_cases h₂ : a = 2
      · exact ⟨α,z+β,S,by rw [shiftY,h₂,map_add]; ring⟩
      exact ⟨α,β,S+C z*x K^(a-3),by
        rw [shiftY,show x K^a = x K^(a-3)*x K^3 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
        ring⟩
    refine ⟨u,v,L,?_⟩
    intro p q G m N i w hm hv
    have hw := (h p q hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,map_pow,subst_x,map_add,subst_C,map_mul,subst_x,he] at hw
    simpa only [map_pow] using hw

theorem Shifts.carry_denominator {z : K}
    (path : Shifts r s c k (center z P) (center z Q) U V) :
    ∃ α β T, ∀ p : ℕ, Carry (center z (P^p)) (center z Q) (U^p) V α (C β+x K*T) := by
  obtain ⟨a,b,T,ht⟩ := path.quadratic_carry
  refine ⟨a,b,T,?_⟩
  intro p
  rw [map_pow]
  intro G m N i v
  simpa only [pow_one] using @ht p 1 G m N i v

end J2
