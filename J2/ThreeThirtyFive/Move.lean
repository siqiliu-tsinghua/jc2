module

public import J2.FivePair.Functional
public import J2.Residue.Terminal

/-! # Pulling a polynomial test through the chart at its first possible index -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyFive
open Polynomial Residue FivePair

variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J v : K} {f : K[X]}
    {i m N r s c k p : ℕ}

/-- Pulling the test polynomial back through the successive translations
does not change its restriction to the parameter zero. -/
theorem pull_weight (h : Shifts r s c k P Q U V) (hm : 0 < m) (W : Plane K) :
    ∃ G, border G = border W ∧
      (Value (P^p) (G*Q) m N i v → Value (U^p) (W*V) m N i v) := by
  induction h generalizing W with
  | refl => exact ⟨_,rfl,id⟩
  | @push U V H a b _ t _ _ _ ih =>
    obtain ⟨G,hg,hh⟩ := ih (subst (x K) (shiftY a (-b)) W)
    refine ⟨G,hg.trans ?_,fun hv => ?_⟩
    · rw [border_subst]
      simp [shiftY,t.ap.ne']
    have he : subst (x K) (shiftY a b) (shiftY a (-b)) = y K := by simp [shiftY]
    have hu := (hh hv).shift hm t.ap b
    rwa [map_pow,map_mul,subst_subst,subst_x,he,subst_id] at hu

private theorem vanish_weights {L : Plane K → K} (hl : Functional P Q m N i L) (hi : i < N)
    (hx : ∀ W, L (x K*W) = 0) (hy : ∀ q : ℕ, Value P (y K^q*Q) m N i 0)
    (G : Plane K) : L G = 0 := by
  rw [hl.on_border hi hx (W := vertical (border G)) (by simp)]
  generalize border G = g
  induction g using Polynomial.induction_on' with
  | add g h ih₁ ih₂ => rw [map_add,hl.add hi,ih₁,ih₂,add_zero]
  | monomial q a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,vertical_C,map_pow,vertical_X,hl.scale hi,
      (hl _).unique (hy q) hi,mul_zero]

theorem first_weights (he : ∀ j ≤ i, ∃ L, Functional P Q m N j L)
    (hi : i < N) (hz : ∀ j < i, ∀ q : ℕ, Value P (y K^q*Q) m N j 0)
    {G W : Plane K} (hg : border G = border W) (hv : Value P (W*Q) m N i v) :
    Value P (G*Q) m N i v := by
  have hx (j : ℕ) (hj : j ≤ i) (L : Plane K → K) (hl : Functional P Q m N j L) :
      ∀ T, L (x K*T) = 0 := by
    induction j generalizing L with
    | zero =>
      intro T
      obtain ⟨_,_,ht,_,hv⟩ := hl (x K*T)
      rw [← hv]
      exact ht.cancel (by omega) (by rw [pow_one,mul_assoc];exact dvd_mul_right _ _)
    | succ j ih =>
      intro T
      obtain ⟨M,hM⟩ := he j (by omega)
      rw [hl.step hM (by omega)]
      exact vanish_weights hM (by omega) (ih (by omega) M hM) (hz j (by omega)) T
  obtain ⟨L,hL⟩ := he i le_rfl
  rw [← (hL W).unique hv hi,← hL.on_border hi (hx i le_rfl L hL) hg]
  exact hL G

end J2.ThreeThirtyFive
