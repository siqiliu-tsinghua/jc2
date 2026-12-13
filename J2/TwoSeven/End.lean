module

public import J2.TwoSeven.Pole

/-! # The support estimate and initial polynomial at either finite center -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open MvPolynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {e : ℕ} {z a b : K}

def shifted (e : ℕ) (z : K) (P : Plane K) :=
  centerFace (mixed 4 1) (↑(4*e:ℕ)) 1 z P

structure EndData (P : Plane K) (e : ℕ) (z b : K) : Prop where
  before : Bound (mixed 4 1) P (↑(4*e:ℕ))
  after : Bound (inward 1 2) (shifted e z P) (-↑(7*e:ℕ))
  edge : ∃ a : K, a ≠ 0 ∧ border (shifted e z P) =
    Polynomial.C a * (Polynomial.X^7*(Polynomial.X-Polynomial.C b))^e

theorem endData (hp : Bound (mixed 4 1) P (↑(4*e:ℕ)))
    (ha : a ≠ 0) (ht : Bound (inward 1 2) (C a*shifted e z P) (-↑(7*e:ℕ)))
    (hf : border (C a*shifted e z P) =
      (Polynomial.X^7*(Polynomial.X-Polynomial.C b))^e) : EndData P e z b := by
  have he : C a⁻¹*(C a*shifted e z P) = shifted e z P := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  refine ⟨hp,he ▸ ht.C_mul a⁻¹,_,inv_ne_zero ha,?_⟩
  conv_lhs => rw [← he,map_mul,border_C,hf]

theorem at_end [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7) :
    ∃ b : K, b ≠ 0 ∧ EndData P 2 (z^4) b ∧ EndData Q 3 (z^4) b := by
  obtain ⟨p,q,f,J,hp,hq,hm,hd,ho,hf,hg,hj,he⟩ := h.monic_column
  have tie := HundredEight.seven (column hm hd ho hf hg hj he)
  obtain ⟨b,hb,hb'⟩ := last_linear hm hd ho
  rw [map_zero,sub_zero] at hb'
  rw [hb'] at hf hg
  exact ⟨b,hb.symm,endData h.leading_left.bound hp tie.first hf,
    endData h.leading_right.bound hq tie.second hg⟩

end J2.TwoSeven
