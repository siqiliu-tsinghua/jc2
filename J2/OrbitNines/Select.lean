module

public import J2.OrbitNines.Weights
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group

/-! # Isolation of the six leading terms in a weighted Hankel matrix -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical

variable [CharZero K] [IsAlgClosed K]
    {p : Fin 3 → K} (h : Model P Q R f J p) {x₁ x₂ : Slot}
    (hr : Read P (vertical (weight p x₁)*vertical (weight p x₂)*Q) P 70 100 g)

namespace Model
include h hr

/-- Up to the selected entry, all the other local residues are zero.
The same assertion also applies to the off-diagonal blocks. -/
theorem selected (hi : 2*i ≤ step x₁+step x₂) :
    Value (center (p x₁.1) P) (center (p x₁.1) (vertical (weight p x₁*weight p x₂)*Q))
      18 100 i (g.coeff i) := by
  have hu : i ≤ 18 := by unfold step at hi; omega
  rw [← map_mul vertical] at hr
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  refine ht.select_local (k := 18) (by rw [h.first,order_pow h.monic.ne_zero,h.order])
    (by decide) (by decide) (by omega) ?_
  intro z k v hz hk he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  by_cases he' : ∃ j, z = p j
  · obtain ⟨j,rfl⟩ := he'
    have hj : j ≠ x₁.1 := fun he => hz (by rw [he])
    rw [h.order j] at he
    subst k
    obtain ⟨F,hF,_⟩ := product h.inj x₁ x₂ j
    obtain ⟨hl,_,hs,_⟩ := limits x₁ x₂ j
    exact early (h.tie j) ⟨F,hF⟩ hl hv (hi.trans_lt (hs hj))
  have hl := h.light z (not_exists.mp he')
  rw [map_mul] at hv
  exact MomentOrder.light (h.source.centered z).single (l := 6) (by omega)
    (by decide) (by omega) hk (by omega) hv

theorem quiet (hi : 2*i ≤ step x₁+step x₂)
    (hs : 2*i < step x₁+step x₂ ∨ x₁ ≠ x₂) : g.coeff i = 0 := by
  obtain ⟨F,hF,_⟩ := product h.inj x₁ x₂ x₁.1
  obtain ⟨hl,he,_,ht⟩ := limits x₁ x₂ x₁.1
  refine early (h.tie x₁.1) ⟨F,hF⟩ hl (h.selected hr hi) ?_
  rcases hs with hh|hh
  · exact hh.trans_le he
  exact ht hh i hi

theorem value (hi : 2*i = step x₁+step x₂) (he : x₁ = x₂) :
    g.coeff i ≠ 0 := by
  subst x₂
  obtain ⟨F,hF,hn⟩ := product h.inj x₁ x₁ x₁.1
  obtain ⟨hl,hh⟩ := top x₁
  intro hz
  have hv := h.selected hr hi.le
  rw [hz] at hv
  exact visible h x₁.1 hF hn hl hv (hi.trans hh)

theorem initial : At (step x₁+step x₂) (expand K 2 g)
      ((expand K 2 g).coeff (step x₁+step x₂)) := by
  have hd : X^(step x₁+step x₂) ∣ expand K 2 g := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_expand (by decide)]
    split
    · exact h.quiet hr (by omega) (.inl (by omega))
    exact rfl
  obtain ⟨W,hw⟩ := hd
  refine ⟨W,hw,?_⟩
  rw [hw,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]

theorem leading : (expand K 2 g).coeff (step x₁+step x₂) ≠ 0 ↔ x₁ = x₂ := by
  constructor
  · intro hn
    by_contra he
    apply hn
    rw [coeff_expand (by decide)]
    split
    · exact h.quiet hr (by omega) (.inr he)
    exact rfl
  intro he
  subst x₂
  rw [← mul_two,coeff_expand_mul (by decide)]
  exact h.value hr (by omega) rfl

end Model

end J2.OrbitNines
