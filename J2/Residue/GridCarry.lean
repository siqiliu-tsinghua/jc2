module

public import J2.Residue.CarryPowers
public import J2.Local.Grid

/-! # Precision of translated multipliers on a ramified grid -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}
  {r s c k D A B d : ℕ} {i : ℤ}

/-- Grid restrictions on common integral translations give additional
precision in the coefficient of the multiplier beyond its linear term. -/
theorem Shifts.grid_carry (path : Shifts r s c k P Q U V) (g : Chart P Q r s D c k)
    (hp : Grid P A B i) (hd : 2 ≤ d)
    (hg : ∀ a, 0 < a → B ∣ a+A → a = 1 ∨ d ≤ a) :
    ∃ α T, ∀ p q : ℕ, Carry (P^p) (Q^q) (U^p) (V^q) α (x K^(d-2)*T) := by
  induction path with
  | refl =>
    refine ⟨0,0,?_⟩
    intro p q G m N i v _ h
    simpa using h
  | @push U V H a z path t _ s hz ih =>
    obtain ⟨α,T,h⟩ := ih
    have h₀ := path.grid g hp
    have hh : idx 0 (r*k) ∈ U.support := by
      have he : Starts U (r*k) := by
        constructor <;> rw [path.border_eq.1]
        · exact g.first.ne
        exact g.first.ord
      exact he.mem
    let S := subst (x K) (shiftY a z) T
    obtain ⟨β,L,he⟩ : ∃ β L, shiftY a z+C α*x K+x K^2*(x K^(d-2)*S) =
        y K+C β*x K+x K^2*(x K^(d-2)*L) := by
      rcases hg a t.ap (h₀.pure s hz g.rp g.kp hh) with ha|ha
      · exact ⟨z+α,S,by rw [shiftY,ha,pow_one,map_add]; ring⟩
      exact ⟨α,S+C z*x K^(a-d),by
        rw [shiftY,show x K^a = x K^2*x K^(d-2)*x K^(a-d) by
          rw [← pow_add,← pow_add,show 2+(d-2)+(a-d) = a by omega]]
        ring⟩
    refine ⟨β,L,?_⟩
    intro p q G m N j v hm hv
    have hw := (h p q hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,map_pow,subst_x,map_mul,map_pow,subst_x,he] at hw
    simpa only [map_pow] using hw

end J2
