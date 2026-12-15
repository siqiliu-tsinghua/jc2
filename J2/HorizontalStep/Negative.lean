module

public import J2.HorizontalStep.Divide
public import J2.Path.Horizontal
public import J2.Path.Step

/-! # Inherited steps at light horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.HorizontalStep
open MvPolynomial

variable {K : Type*} [Field K] {P Q T H : Plane K} {z t : K}
    {r s g A b M B u v D c k n p q i j l : ℕ}

/-- The low ordinate on the left side is read from the same vertex
as the low abscissa. -/
theorem bottom (h : Segment P r n b p q i j l) :
    Top (-axis 1) (face (mixed i j) (r*((i:ℤ)*b-j*n)) P) (-(↑(r*q:ℕ))) := by
  have he : (i:ℤ)*↑(r*q:ℕ)-j*↑(r*p:ℕ) = r*((i:ℤ)*b-j*n) := by rw [mixed_scaled,h.level]
  have hm := mixed_left_mem (homogeneous_face _ _ _) h.up h.bottom he
  refine top_of_mem ?_ hm (by rw [wt_neg,wt_axis,idx_right])
  intro a ha
  have hx := h.bottom.bound _ ha
  have hy := (mem_face_iff.mp ha).2
  rw [wt_neg,wt_axis,neg_le_neg_iff] at hx ⊢
  rw [wt_mixed] at hy
  apply le_of_mul_le_mul_left _ h.up
  have := mul_le_mul_of_nonneg_left hx h.vp.le
  omega

variable [CharZero K] [IsAlgClosed K]

theorem vertex (h : Branch P Q H z g r s M B u v D c k)
    (w : Normal P Q r s A b)
    (e : Segment (translateX t P) r n b p q i j l) (hn : n < b) :
    Vertex (mixed u v) P (↑(r*D:ℕ)) t (mixed i j) (↑(r*b:ℕ)) (r*((i:ℤ)*b-j*n)) := by
  have hw := w.translate t
  have hv := Opposite.slope e.toRising hw.minimal hw.data hn e.primitive
  have hp := mul_pos (Nat.cast_pos (α := ℤ) |>.mpr w.data.left_pos)
    (e.up.trans_le (hw.minimal.mixed_lower hw.data e.up e.top.bound))
  refine ⟨h.transfer.top.bound,h.edge.horizontal,w.minimal.horizontal w.left,e.top,e.height,
    Nat.cast_pos.mpr (Nat.mul_pos w.data.left_pos w.pos),hp,?_⟩
  have hg : mixed i j 0 + mixed i j 1 ≤ 0 := by rw [mixed_zero,mixed_one]; omega
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h.transfer.pos.le hg)
    (mul_pos h.transfer.sum hp)

/-- Both coordinates of the next vertex are multiples of the step.
In particular this uses the step from a different horizontal centre. -/
theorem coordinates (h : Branch P Q H z g r s M B u v D c k)
    (w : Normal P Q r s A b)
    (e : Segment (translateX t P) r n b p q i j l) (hn : n < b) :
    denominator D c ∣ p ∧ denominator D c ∣ q := by
  have g := vertex h w e hn
  have hx := g.dvd h.transfer h.minimal.keller (scales_max (-axis 0))
  have hy := g.dvd h.transfer h.minimal.keller (scales_max (-axis 1))
  rw [e.bottom.weightMax,h.edge.cast_sum,mul_neg,dvd_neg] at hx
  rw [(bottom e).weightMax,h.edge.cast_sum,mul_neg,dvd_neg] at hy
  exact ⟨denominator_dvd h.edge.dp (cancel_step w.data.left_pos hx),
    denominator_dvd h.edge.dp (cancel_step w.data.left_pos hy)⟩

open Sieve

/-- Check just the first edge with the transferred denominator. Below
that endpoint the usual incoming test is sufficient. -/
def initial (d n b : ℕ) : Bool :=
  (List.range n).any fun p =>
    decide (d ∣ p) && (List.range b).any fun q =>
      let l := (n-p).gcd (b-q)
      let i := (n-p)/l
      let j := (b-q)/l
      let w := i*b-j*n
      decide (d ∣ q ∧ p < q ∧ i < j ∧ i ≤ w ∧ w+n < b) &&
        (decide (w ∣ q-p) || someUpTo l fun a => decide (0 < a ∧ w ∣ (j-i)*a)) &&
        incoming n p q j i

theorem permitted (h : Branch P Q H z g r s M B u v D c k)
    (w : Horizontal P Q T r s A b) (hp : 0 < (row T).rootMultiplicity t)
    (hn : (row T).rootMultiplicity t < b) :
    initial (denominator D c) ((row T).rootMultiplicity t) b = true := by
  have hw := w.translate t
  obtain ⟨_,_,hr⟩ := Opposite.first_slope hw.minimal hw.data.left_pos hp
    (hw.minimal.horizontal hw.left) (w.bottom t)
  obtain ⟨i,j,hij,hr'⟩ := Opposite.primitive hr
  obtain ⟨p,q,l,e⟩ := hr'.segment hij hw.minimal hw.data
  obtain ⟨hd,hd'⟩ := coordinates h w.toNormal e hn
  obtain ⟨hj,hl,hl',_,h₁,h₂⟩ := e.negative_data hw.minimal hw.data hn
  obtain ⟨he,he',he''⟩ := e.primitive_pair
  refine List.any_eq_true.mpr ⟨p,List.mem_range.mpr e.left,?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hd,List.any_eq_true.mpr ⟨q,List.mem_range.mpr e.low,?_⟩⟩
  dsimp only
  rw [he,he',he'',Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ⟨hd',h₁,hj,hl,hl'⟩,?_⟩,?_⟩
  · rw [Bool.or_eq_true]
    rcases h₂ with h₃|⟨a,ha,h₃⟩
    · exact .inl (decide_eq_true h₃)
    exact .inr (someUpTo_of ha (decide_eq_true h₃))
  by_cases hp : 0 < p
  · obtain ⟨_,_,hu,ht,hs⟩ := e.previous hw.minimal hw.data.left_pos hp
    exact ht.incoming hu hw.minimal hw.data h₁ hs e.left.le
  rw [show p = 0 by omega]
  exact incoming_zero (by omega) _ _ _

end J2.HorizontalStep
