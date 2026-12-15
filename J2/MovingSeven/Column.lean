module

public import J2.MovingSeven.Lone
public import J2.MovingSeven.Certificates
public import J2.TwoTwentyEight.Pole

/-! # The two angular possibilities before and after lowering the parent -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial Poles Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K}
  {J b z : K} {k m : ℕ}

/-- Reciprocal changes of scale in x and y fix every coefficient
on the edge j = k+i after the monic normalization. -/
def normalize (b : K) (k : ℕ) := dilate b⁻¹ b (b^k)⁻¹

theorem cap_normalize (h : Trapezoid P 1 m k) (b : K) :
    Trapezoid (normalize b k P) 1 m k :=
  ⟨h.left.dilate _ _ _,h.right.dilate _ _ _⟩

theorem fixed_edge (h : Trapezoid P 1 m k) (hb : b ≠ 0) :
    border (Moment.tilt 1 m k (normalize b k P)) = border (Moment.tilt 1 m k P) := by
  ext t
  rw [border_coeff,border_coeff]
  change entry _ 0 t = entry _ 0 t
  rcases le_or_gt t m with ht|ht
  · rw [(cap_normalize h b).read (Nat.sub_add_cancel ht) (Nat.add_zero _),
      h.read (Nat.sub_add_cancel ht) (Nat.add_zero _),normalize,entry_dilate,
      one_mul,pow_add,inv_pow,mul_left_comm (b^(m-t))⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hb),
      mul_one,inv_mul_cancel₀ (pow_ne_zero _ hb),one_mul]
  rw [← slice_coeff,← slice_coeff,(tilt_height _ _ _ _).slice_zero (by omega),
    (tilt_height _ _ _ _).slice_zero (by omega)]

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 2 3 4 3 16 P Q f J where
  root : f.rootMultiplicity 0 = 7
  orders : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7

namespace Column

theorem dichotomy (h : Column P Q f J) :
    Lone P Q f J ∨ ∃ b j : K, b ≠ 0 ∧
      Sevens (normalize b 32 P) (normalize b 48 Q) (scaled b 16 f) j := by
  by_cases hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact Or.inl ⟨h.toFace,h.root,hs⟩
  push Not at hs
  obtain ⟨b,hb,hm⟩ := hs
  have h₁ := (h.orders b).resolve_left (by omega)
  obtain ⟨j,hj⟩ := h.rescale_xy hb (inv_ne_zero hb)
  exact Or.inr ⟨b,j,hb,hj,by rw [scaled_order_at hb h.monic.ne_zero,mul_zero,h.root],
    by rw [scaled_order_at hb h.monic.ne_zero,mul_one,h₁],
    Twin.simple_rest h.monic.ne_zero h.degree h.root hb h₁ h.orders⟩

variable [CharZero K] [IsAlgClosed K]

theorem nonzero (h : Column P Q f J) (ha : AtIndex P Q 32 100 4 0) : False := by
  rcases h.dichotomy with g|⟨b,j,hb,g⟩
  · obtain ⟨_,_,_,_,_,hn⟩ := g.quotient
    exact hn ha
  obtain ⟨B,R,hR,he⟩ := ha
  apply g.pole_at (w := 0) _ rfl
  refine ⟨_,_,hR.scale b⁻¹ hb (inv_ne_zero (pow_ne_zero _ hb)) _,?_⟩
  rw [entry_dilate,he,mul_zero]

theorem impossible (h : Column P Q f J) (hp : Trapezoid P 1 8 32)
    (hq : Trapezoid Q 1 12 48) (hz : z ≠ 0)
    (hU : border (center z (Moment.tilt 1 8 32 P)) = X^8) : False := by
  rcases h.dichotomy with g|⟨b,j,hb,g⟩
  · exact g.impossible hp hq hz hU
  apply Upper.impossible (z := z) (J := j) (f := scaled b 16 f)
    (P := normalize b 32 P) (Q := normalize b 48 Q)
  refine ⟨g,cap_normalize hp b,cap_normalize hq b,hz,?_⟩
  rw [border_center,fixed_edge hp hb]
  rwa [border_center] at hU

end Column

end J2.MovingSeven
