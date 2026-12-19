module

public import J2.ThreeEightyFour.HalfParts

/-! # Five off-diagonal readings of the first moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z u v : K} {H A B f g s : K[X]} {i j k : ℕ}

variable {M : ℕ → K[X]} {V : K[X]} {r w c d : K}

namespace Values

variable (h : Values P Q M) (p : Site P Q f g s u J)
include h p

omit [CharZero K] [IsAlgClosed K] in
theorem first (hi : i ≤ 15) (he : 1+(j+69) = 2*i+45) :
    Amplitude (border (expandAt 46 P)^2)
      (X^j*(border (expandAt 46 P)*coeffX (expandAt 69 Q) 1-
        coeffX (expandAt 46 P) 1*border (expandAt 69 Q))) ((M j).coeff i) := by
  have ht := (h.next p hi he).amplitude (by decide) (by decide) p.term.da
    (.inl rfl) (by omega)
  rw [map_mul,border_vertical,coeffX_vertical_mul] at ht
  apply ht.congr
  exact ⟨0,by ring⟩

omit [CharZero K] [IsAlgClosed K] in
theorem second (hi : i ≤ 15) (he : 2+(j+69) = 2*i+45) :
    Amplitude (border (expandAt 46 P)^3)
      (X^j*secondNumerator (border (expandAt 46 P)) (border (expandAt 69 Q))
        (coeffX (expandAt 46 P) 1) (coeffX (expandAt 69 Q) 1)
        (coeffX (expandAt 46 P) 2) (coeffX (expandAt 69 Q) 2)) ((M j).coeff i) := by
  have ht := (h.next p hi he).second (by decide) (by decide) p.term.da
  rw [map_mul,border_vertical,coeffX_vertical_mul,coeffX_vertical_mul] at ht
  apply ht.congr
  unfold secondNumerator
  exact ⟨0,by ring⟩

end Values

structure Readings (M : ℕ → K[X]) (w v r p x y z t : K) : Prop where
  low : ∀ j ≤ 4, ∀ i, 2*i < 24+j → (M j).coeff i = 0
  base : (M 0).coeff 12 = x
  left : (M 2).coeff 13 = y
  right : (M 4).coeff 14 = z
  b₁ : (M 1).coeff 13 = -(7*w*y/2+r*x)
  b₃ : (M 3).coeff 14 = -(11*w*z/2+3*r*y)
  e₀ : (M 0).coeff 13 = (7*w^2/2-4*v)*y+(w*r-4*p/3)*x
  e₂ : (M 2).coeff 14 = (11*w^2-6*v)*z+(19*w*r/2-10*p/3)*y+r^2*x
  e₄ : (M 4).coeff 15 = (45*w^2/2-8*v)*t+(26*w*r-16*p/3)*z+6*r^2*y

set_option maxHeartbeats 650000 in
omit [IsAlgClosed K] in
theorem Values.read (h : Values P Q M) (p : Site P Q f g s u J)
    (t : Rows (border (expandAt 46 P)) (border (expandAt 69 Q))
      (TwoTwentyEight.line 46 1 P) (TwoTwentyEight.line 69 1 Q)
      (TwoTwentyEight.line 46 2 P) (TwoTwentyEight.line 69 2 Q) V r w c d) :
    Readings M w (V.coeff 3/2) r (V.coeff 1/2)
      (u*s.coeff 12) (u*s.coeff 13) (u*s.coeff 14) (u*s.coeff 15) := by
  have hd : 2 ≤ (border (expandAt 46 P)).natDegree := by rw [p.term.da]; decide
  have d0 := h.diagonal p (i := 12) (j := 0) (by decide) rfl
  have a0 := h.edge p (i := 12) (j := 0) (by decide) rfl
  rw [d0] at a0
  have d1 := h.diagonal p (i := 13) (j := 2) (by decide) rfl
  have a1 := h.edge p (i := 13) (j := 2) (by decide) rfl
  rw [d1] at a1
  have d2 := h.diagonal p (i := 14) (j := 4) (by decide) rfl
  have a2 := h.edge p (i := 14) (j := 4) (by decide) rfl
  rw [d2] at a2
  have d3 := h.diagonal p (i := 15) (j := 6) (by decide) rfl
  have a3 := h.edge p (i := 15) (j := 6) (by decide) rfl
  rw [d3] at a3
  have b0 := h.first p (i := 13) (j := 1) (by decide) rfl
  have g0 := t.read_first (j := 1) hd a0 a1 b0
  have o0 := odd_moment p.term (j := 1) (by decide)
  have b1 := h.first p (i := 14) (j := 3) (by decide) rfl
  have g1 := t.read_first (j := 3) hd a1 a2 b1
  have o1 := odd_moment p.term (j := 3) (by decide)
  have b2 := h.first p (i := 15) (j := 5) (by decide) rfl
  have g2 := t.read_first (j := 5) hd a2 a3 b2
  have o2 := odd_moment p.term (j := 5) (by decide)
  have e0 := t.read_second (j := 0) (p := 0) p.term.da p.term.db (by decide)
    (.inl rfl) a0 o0 a1 (.inl rfl) b0 (h.second p (i := 13) (j := 0) (by decide) rfl)
  have e1 := t.read_second (j := 2) p.term.da p.term.db (by decide)
    (.inr o0) a1 o1 a2 (.inr b0) b1 (h.second p (i := 14) (j := 2) (by decide) rfl)
  have e2 := t.read_second (j := 4) p.term.da p.term.db (by decide)
    (.inr o1) a2 o2 a3 (.inr b1) b2 (h.second p (i := 15) (j := 4) (by decide) rfl)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at g0 g1 g2 e0 e1 e2
  refine ⟨fun j hj i hi => h.early p (by omega) (by omega) (by omega),d0,d1,d2,?_,?_,?_,?_,?_⟩
  · rw [g0]; ring
  · rw [g1]; ring
  · rw [g0] at e0; linear_combination e0/2
  · rw [g0,g1] at e1; linear_combination e1/2
  rw [g1,g2] at e2; linear_combination e2/2

end J2.ThreeEightyFour.Half
