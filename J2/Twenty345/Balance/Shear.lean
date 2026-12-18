module

public import J2.Twenty345.Reverse.Small
public import J2.Twenty345.Variation.End

/-! # Eliminating the common first displacement without changing the exterior face -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}

namespace Window
variable (g : Window P Q R f J 3)
include g

omit [CharZero K] [IsAlgClosed K] in
theorem shear (c : K) :
    Window (subst (x K) (shiftY 1 c) P) (subst (x K) (shiftY 1 c) Q)
      (subst (x K) (shiftY 1 c) R) f J 3 := by
  let w := dir 2 (↑(3:ℕ))
  have hx : MvPolynomial.IsWeightedHomogeneous w (x K) (w 0) := MvPolynomial.isWeightedHomogeneous_X _ _ _
  have hy : MvPolynomial.IsWeightedHomogeneous w (y K) (w 1) := MvPolynomial.isWeightedHomogeneous_X _ _ _
  have h₁ := ((bound_x K w).pow 1).C_mul c
  have h₂ := (bound_y K w).add (h₁.mono (by decide : (↑(1:ℕ):ℤ)*w 0 ≤ w 1))
  refine ⟨shift g.toInput (by decide : 0 < 1) (by decide) c,.inr rfl,
    g.level.subst (bound_x _ _) h₂,?_⟩
  unfold MonoRow
  rw [shiftY,g.level.face_subst (bound_x _ _) h₂,map_add,h₁.face_zero (by decide),
    add_zero,hx.weightedHomogeneousComponent_same,hy.weightedHomogeneousComponent_same,
    subst_id]
  exact g.split

theorem normalize : ∃ U V W, Window U V W f J 3 ∧ coeffX U 1 = 0 := by
  obtain ⟨c,hc⟩ := Variation.first_row g.toInput
  exact ⟨_,_,_,g.shear c,by rw [Variation.first_shift _ _ (by decide),ite_eq_left rfl];exact hc⟩

theorem quiet (hp : coeffX P 1 = 0) (j : ℕ) : (g.moment (y K^j)).coeff 7 = 0 := by
  choose T ht using MomentOrder.moment_table g.table (by decide) (by decide)
  obtain ⟨α,k,h₀⟩ := g.toInput.spots
  have hh := Variation.seventh g.toInput h₀ ht (B := 0) (by simp [hp]) j
  rw [g.powers ht]
  simp [Variation.act] at hh
  exact hh
end Window

end J2.Twenty345.Reverse
