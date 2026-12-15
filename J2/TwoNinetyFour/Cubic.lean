module

public import J2.Residue.CarryQuadratic

/-! # Keeping three translation coefficients in a reversed residue -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q R U V H : Plane K} {f : Polynomial K} {z J : K}

theorem cubic_swap {r s c k : ℕ} (path : Shifts r s c k P Q U V) :
    ∃ α β γ T, ∀ p : ℕ, Carry Q (P^p) V (U^p) α (C β+x K*(C γ+x K*T)) := by
  induction path with
  | refl =>
    refine ⟨0,0,0,0,?_⟩
    intro p G m N i v _ h
    simpa using h
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,β,γ,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨u,v,w,L,he⟩ : ∃ u v w L,
        shiftY a z+C α*x K+x K^2*(C β+x K*(C γ+x K*S)) =
          y K+C u*x K+x K^2*(C v+x K*(C w+x K*L)) := by
      have ha := t.ap
      by_cases h₁ : a = 1
      · exact ⟨z+α,β,γ,S,by rw [shiftY,h₁,pow_one,map_add]; ring⟩
      by_cases h₂ : a = 2
      · exact ⟨α,z+β,γ,S,by rw [shiftY,h₂,map_add]; ring⟩
      by_cases h₃ : a = 3
      · exact ⟨α,β,z+γ,S,by rw [shiftY,h₃,map_add]; ring⟩
      exact ⟨α,β,γ,S+C z*x K^(a-4),by
        rw [shiftY,show x K^a = x K^(a-4)*x K^4 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
        ring⟩
    refine ⟨u,v,w,L,?_⟩
    intro p G m N i q hm hv
    have hw := (h p hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,map_pow,subst_x,map_add,subst_C,map_mul,subst_x,map_add,subst_C,
      map_mul,subst_x,he] at hw
    simpa only [map_pow] using hw

def cubic (z a b c : K) := y K-C z-C a*x K-C b*x K^2-C c*x K^3

theorem cubic_bound (z a b c : K) : Bound (dir 1 2) (cubic z a b c) 3 :=
  ((((bound_y _ _).mono (by decide)).sub ((bound_C _ _).mono (by decide))).sub
    (((bound_x _ _).C_mul _).mono (by decide))).sub
    ((((bound_x _ _).pow 2).C_mul _).mono (by decide)) |>.sub
    ((((bound_x _ _).pow 3).C_mul _).mono (by decide))

theorem cubic_test (z a b c : K) (T : Plane K) :
    ∃ W, test 24 7 z a (zoom 24 7 (C b+x K*(C c+x K*T))) (cubic z a b c) =
      x K^24*W ∧ border W = Polynomial.X := by
  refine ⟨y K+x K^4*zoom 24 7 T,?_,by simp⟩
  simp only [test,cubic,zoom,map_mul,map_add,map_sub,map_pow,subst_y,subst_x,subst_C]
  ring

end J2.TwoNinetyFour
