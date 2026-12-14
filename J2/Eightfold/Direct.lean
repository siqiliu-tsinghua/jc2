module

public import J2.Eightfold.Mark
public import J2.Residue.AtFace
public import J2.Residue.Horizontal

/-! # The pole budget for rows of marked eightfold crossings -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T R : Plane K}
    {z t : K} {A M B g n : ℕ} {L : Polynomial K}

theorem direct (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (hm : Mark B (GD.unitLeading (col H)) (z^3))
    (hp : Top (axis 1) P (↑(2*B:ℕ))) (hr : Fraction P Q (2*B) L R)
    (hd : L*slice P (2*B) ≠ 0) :
    slice R (2*B-1) ≠ 0 ∧ (L*slice P (2*B)).rootMultiplicity 0 ≤
      (slice R (2*B-1)).rootMultiplicity 0 + 3 := by
  obtain ⟨U,V,T,W,J,hf,hw,hT,hx⟩ :=
    h.face_piece hp (by have := hm.size; omega) (e := 6) rfl (N := 30) (by decide) hr
  have h₁ : X^3 ∣ slice W (2*B-1) := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact earlier hf hm hw hi
  have h₂ : (slice W (2*B-1)).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact third hf hm hw hT
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 3 < 30) h₁ h₂
  exact ⟨h₃,by omega⟩

theorem translated (h : Horizontal P Q T 2 3 A B)
    (hr : Fraction P Q (2*B) L R) (hd : L*slice P (2*B) ≠ 0)
    (g : Branch (translateX t P) (translateX t Q) H z (A+B) 2 3 M B 3 1 3 2 8)
    (hm : Mark B (GD.unitLeading (col H)) (z^3)) :
    slice R (2*B-1) ≠ 0 ∧ (L*slice P (2*B)).rootMultiplicity t ≤
      (slice R (2*B-1)).rootMultiplicity t + 3 := by
  have h₀ := h.translate t
  have ht := direct g hm (h₀.minimal.horizontal h₀.left) (hr.translate t)
  rw [slice_translateX,slice_translateX,← mul_comp] at ht
  obtain ⟨hn,hx⟩ := ht (mt comp_X_add_C_eq_zero_iff.mp hd)
  have hu : slice R (2*B-1) ≠ 0 := fun e => hn (comp_X_add_C_eq_zero_iff.mpr e)
  rw [order_comp hd (by simp),order_comp hu (by simp),eval_add,eval_X,eval_C,zero_add] at hx
  exact ⟨hu,hx⟩

/-- Each marked centre uses at least `2*n` places but the pole of the
primitive has order at most two. -/
theorem marked_places (h : Horizontal P Q T 2 3 A B) (hl : n+A < n*(A/B))
    (hc : ∀ t : K, B < (row T).rootMultiplicity t →
      2*n ≤ (row T).rootMultiplicity t ∧
      ∃ M H z, Branch (translateX t P) (translateX t Q) H z (A+B) 2 3 M B 3 1 3 2 8 ∧
        Mark B (GD.unitLeading (col H)) (z^3)) : False := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n',R,hr⟩ := fraction hp.bound (by have := h.pos; omega) hq.bound
  have ha := pow_ne_zero n' h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  obtain ⟨t,ht⟩ := h.heavy
  obtain ⟨_,_,_,_,g,hm⟩ := hc t ht
  have hn := (translated h hr hd g hm).1
  obtain ⟨u,hu,he⟩ := h.large_pole hr ha hn (Nat.div_mul_le_self _ _) hl
  obtain ⟨ho,_,_,_,hg,hmu⟩ := hc u hu
  have hw := (translated h hr hd hg hmu).2
  have hw' := Nat.mul_le_mul_left n hw
  rw [mul_add] at hw' he
  omega

end J2.Eightfold
