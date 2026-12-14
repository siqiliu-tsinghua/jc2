module

public import J2.Poles.SevenRegular
public import J2.Poles.Light

/-! # Sevenfold columns in ratio 3:5 with a nonconstant highest coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K} {g a : ℕ}
variable {m : ℕ} {f W : Polynomial K} {J : K}
open OneSixtyFive.Seven Moment

theorem principal_seven (h : Principal 3 5 3 2 m 7 9 P Q f W J)
    (hw : CornerBound (dir 1 (↑(3+1:ℕ))) P 9 (3*m))
    (hm : 9 < m) (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) : False := by
  obtain ⟨U,V,g,hU⟩ := h.lower (h.seven_moments hs).1 (by decide) hw
  have hV := g.right (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hU
  obtain ⟨_,A,B,t,hn⟩ := g.seven_moments hs
  have hp : Box U 9 (3*m) := ⟨hU,g.poly.height⟩
  have hq : Box V 15 (5*m) := ⟨hV,g.secondHeight⟩
  have hj := Data.seven_order hp hq g.equation
  have ho : (slice V (5*m)).eval 0 = 1 := by
    rw [slice_border,g.second,← (show (f^5).natDegree = 5*m by rw [Polynomial.natDegree_pow,g.deg])]
    exact (g.monic.pow 5).coeff_natDegree
  have hd := t.divA
  rw [pow_two] at hd
  have he := Moment.read hq (hp.mul hp) t.boxA (by decide) rfl (by omega) hd
  rw [hp.turn_mul hp,← pow_two] at he
  have hl := he.1.zero_unit (i := m+3) (by decide) (hq.turn_top ho) (hj.power 2)
    (by omega) (by push_cast; omega)
  rw [slice_coeff,t.boxA.read (show 4+1 = 5 from rfl) (show 3+(m+3) = m+6 by omega)] at hl
  exact hn hl

theorem seventh (h : Branch P Q H z 48 3 5 33 12 3 1 3 2 7)
    (w : Normal P Q 3 5 36 12) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 9) rfl (.inl (by decide))
  apply principal_seven g hp (by decide)
  intro t ht
  rw [ho]
  exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using ht)

end J2.TwoForty
