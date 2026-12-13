module

public import J2.GD.Sieve

/-! # Oriented consecutive sides of the upper Newton boundary -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K}
  {r s g M B p q u v i j l : ℕ} {α : K}

/-- The endpoints are recorded before multiplication by the common exponent. -/
structure Segment (P : Plane K) (r M B p q u v l : ℕ) : Prop extends Rising P r M B u v where
  primitive : u.Coprime v
  pos : 0 < l
  width : M = p+u*l
  rise : B = q+v*l
  bottom : Top (-axis 0) (face (mixed u v) (r*((u:ℤ)*B-v*M)) P) (-(↑(r*p:ℕ)))

theorem Rising.segment [CharZero K] (h : Rising P r M B u v) (hc : u.Coprime v)
    (hk : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s) :
    ∃ p q l, Segment P r M B p q u v l := by
  obtain ⟨p,q,hp,hq,he,hl⟩ := h.lower hk hd
  obtain ⟨l,h₁,h₂⟩ := primitive_step hc (by exact_mod_cast h.up) he hp.le hq.le
  exact ⟨p,q,l,h,hc,Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at h₁; omega),h₁,h₂,hl⟩

theorem Rising.corner_mem (h : Rising P r M B u v) : idx (r*M) (r*B) ∈ P.support :=
  (mem_face_iff.mp (mixed_right_mem (homogeneous_face _ _ _) h.vp h.height
    (mixed_scaled r M B u v))).1

namespace Segment

theorem up' (h : Segment P r M B p q u v l) : 0 < u := by exact_mod_cast h.up
theorem vp' (h : Segment P r M B p q u v l) : 0 < v := by exact_mod_cast h.vp

theorem left (h : Segment P r M B p q u v l) : p < M := by
  rw [h.width]; exact Nat.lt_add_of_pos_right (Nat.mul_pos h.up' h.pos)

theorem low (h : Segment P r M B p q u v l) : q < B := by
  rw [h.rise]; exact Nat.lt_add_of_pos_right (Nat.mul_pos h.vp' h.pos)

theorem level (h : Segment P r M B p q u v l) :
    (u:ℤ)*q-v*p = (u:ℤ)*B-v*M := by rw [h.width,h.rise]; push_cast; ring

theorem previous [CharZero K] (h : Segment P r M B p q u v l) (hk : MinBad P Q)
    (hr : 0 < r) (hp : 0 < p) :
    ∃ i j : ℕ, i.Coprime j ∧ Rising P r p q i j ∧ v*i < u*j := by
  obtain ⟨_,_,ht⟩ := h.toRising.prev hk hp hr h.level h.bottom
  obtain ⟨i,j,hc,h'⟩ := Opposite.primitive ht
  refine ⟨i,j,hc,h',?_⟩
  have hh := h'.top.bound _ h.toRising.corner_mem
  have hs : wt (mixed i j) (idx (r*M) (r*B)) < r*((i:ℤ)*q-j*p) := by
    apply hh.lt_of_ne
    intro he
    have hn := h'.height.bound _ (mem_face_iff.mpr ⟨h.toRising.corner_mem,he⟩)
    rw [wt_axis,idx_right] at hn
    exact (Nat.mul_lt_mul_of_pos_left h.low hr).not_ge (by exact_mod_cast hn)
  rw [wt_mixed,idx_left,idx_right,mixed_scaled] at hs
  have hlt := lt_of_mul_lt_mul_left hs (Int.natCast_nonneg r)
  rw [h.rise,h.width] at hlt
  push_cast at hlt
  apply Nat.cast_lt (α := ℤ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul]
  apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg l)
  linear_combination hlt

theorem row_order (h : Segment P r M B p q u v l) (hr : 0 < r)
    (hh : IsWeightedHomogeneous (mixed u v) H ((u:ℤ)*B-v*M)) (hn : H ≠ 0)
    (ha : α ≠ 0) (he : face (mixed u v) (r*((u:ℤ)*B-v*M)) P = C α*H^r) :
    (row H).rootMultiplicity 0 = p := by
  have ht := profile_bottom hh (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; exact h.up.ne') hn
  rw [profile_zero,← row_order_zero] at ht
  have hb := h.bottom
  rw [he,Nat.cast_mul,← mul_neg] at hb
  have hi := hb.unique ((ht.pow r).C_mul ha)
  have := mul_left_cancel₀ (Nat.cast_ne_zero (R := ℤ) |>.mpr hr.ne') hi
  omega

end Segment
end J2
