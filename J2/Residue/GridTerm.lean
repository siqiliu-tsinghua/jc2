module

public import J2.Residue.CarryPowers
public import J2.Local.Grid

/-! # The first possible translation on a ramified grid -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K}
  {r s c k D A B d : ℕ} {i : ℤ}

theorem Shifts.grid_term {l : ℕ} (path : Shifts r s c k P Q U V) (g : Chart P Q r s D c k)
    (hp : Grid P A B i) (hl : 2 ≤ l) (hd : l ≤ d)
    (hg : ∀ a, 0 < a → B ∣ a+A → a = l ∨ d ≤ a) :
    ∃ β T, Carry P Q U V 0 (C β*x K^(l-2)+x K^(d-2)*T) := by
  induction path with
  | refl =>
    refine ⟨0,0,?_⟩
    intro G m N l v _ h
    simpa using h
  | @push U V H a z path t _ s hz ih =>
    obtain ⟨β,T,h⟩ := ih
    have h₀ := path.grid g hp
    have hh : idx 0 (r*k) ∈ U.support := by
      have he : Starts U (r*k) := by
        constructor <;> rw [path.border_eq.1]
        · exact g.first.ne
        exact g.first.ord
      exact he.mem
    let S := subst (x K) (shiftY a z) T
    obtain ⟨b,L,he⟩ : ∃ b L, shiftY a z+C 0*x K+x K^2*(C β*x K^(l-2)+x K^(d-2)*S) =
        y K+C 0*x K+x K^2*(C b*x K^(l-2)+x K^(d-2)*L) := by
      rcases hg a t.ap (h₀.pure s hz g.rp g.kp hh) with ha|ha
      · exact ⟨z+β,S,by rw [shiftY,ha,map_add,show x K^l = x K^2*x K^(l-2) by
          rw [← pow_add,show 2+(l-2) = l by omega]]; ring⟩
      exact ⟨β,S+C z*x K^(a-d),by
        rw [shiftY,show x K^a = x K^2*x K^(d-2)*x K^(a-d) by
          rw [← pow_add,← pow_add,show 2+(d-2)+(a-d) = a by omega]]
        ring⟩
    refine ⟨b,L,?_⟩
    intro G m N l v hm hv
    have hw := (h hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,subst_x,map_add,map_mul,subst_C,map_pow,subst_x,map_mul,map_pow,subst_x,he] at hw
    exact hw

end J2
