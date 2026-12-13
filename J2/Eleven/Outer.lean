module

public import J2.Eleven.Column
public import J2.Transfer.Regular

/-! # Outer witnesses and translation to slope one -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R : Plane K} {J : K} {γ : ℕ}
open Residue Poles

namespace Data
variable (h : Data γ P Q R f J)
include h

theorem tall : Tall P 9 2 (f^3) := by
  have hn := pow_ne_zero 3 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,?_,by rw [natDegree_pow,h.degree]; decide⟩
  apply not_full_of_order hn (z := 0)
  · rw [order_pow h.monic.ne_zero,h.root]; decide
  · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; decide

theorem layerQ : Layer 0 1 12 Q 12 (f^4) :=
  layer_border h.second (pow_ne_zero 4 h.monic.ne_zero) 12

variable [CharZero K] [IsAlgClosed K]

theorem outer : Guides P 9 Q 12 12 ∧ OuterOrders P 36 9 := by
  obtain ⟨hg,hw⟩ := h.tall.outer h.layerQ h.jn
    (by decide : (↑(19:ℕ):ℤ) = 9+12-2) h.equation
  refine ⟨hg,⟨by decide,?_,?_⟩⟩
  · rw [MvPolynomial.mem_support_iff,← border_coeff,h.table.monic.border_top]
    exact one_ne_zero
  intro w a hy hx ha hP z
  have ht := (hw hy hx ha hP z).2
  omega

theorem guide {w : Weight} (hy : 0 < w 1) (hx : w 0 < 4*w 1)
    (hp : Level w P 36) : Level w Q 48 := by
  obtain ⟨b,hb⟩ := top_exists w h.layerQ.top.nonzero
  have ht := top_of_mem hp h.outer.2.vertex (by simp [wt_idx])
  have he := h.outer.1 hy (by omega) ht hb
  exact hb.bound.mono (by omega)

theorem paired (hp : Bound (axis 0) P 9) : Bound (axis 0) Q 12 :=
  h.outer.1.right (by decide) (by decide) h.outer.2.vertex (by decide) hp h.table.monic.bound

theorem witness (hγ : 0 < γ) : OuterWitness P 36 9 γ := by
  let G := 36*γ-9
  let H := 48*γ-12
  have he : 9+G = 3*12*γ := by dsimp [G]; omega
  have hf : 12+H = 4*12*γ := by dsimp [H]; omega
  have hj := h.table.source h.source (by decide) he hf
  apply h.outer.2.detect (by decide) h.table hγ hj.single _ h.pole
    (d := 13*γ-3) <;> omega

theorem lower (hγ : 0 < γ) :
    ∃ U V T : Plane K, Data γ U V T f J ∧ Level (dir 1 1) U 36 := by
  let A := fun U => ∃ V T, Data γ U V T f J
  have step : ∀ ⦃U l⦄ (b : K), A U → 0 < l → l ≤ γ → A (subst (x K) (shiftY l b) U) := by
    rintro U l b ⟨V,T,g⟩ hl hu
    exact ⟨_,_,g.shear hl hu b⟩
  obtain ⟨U,⟨V,T,g⟩,hv⟩ := OuterWitness.lower (m := 36) (E := 9)
    (by decide) (by decide) A (by rintro U ⟨V,T,g⟩; exact g.witness hγ) step
    (show A P from ⟨Q,R,h⟩) hγ le_rfl h.table.first
  exact ⟨U,V,T,g,hv⟩

end Data
end J2.Eleven
