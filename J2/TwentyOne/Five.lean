module

public import J2.Poles.EndForm
public import J2.Poles.Five
public import J2.Residue.Multiplier
public import J2.Cluster.Choices

/-! # The weighted residue of a fivefold point on a cubic cover -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable [CharZero K] [IsAlgClosed K]

/-- The characteristic denominator has degree ten. At the leading index
the multiplier is its value at the center, even after integral shears. -/
theorem five (h : Chart (center z P) (center z Q) 2 3 12 4 5) (hz : z ≠ 0)
    (hv : Value (center z P) (center z (y K*Q)) 10 160 14 0) : False := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 7 3) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 1) rfl (by decide) rfl
  obtain ⟨α,T,hh⟩ := path.carry
  obtain ⟨R,hr,he',hd⟩ := hh.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide) ha
  have ht : border (test 7 3 z α (zoom 7 3 T) (y K)) = C z := by
    simp [test,border_x]
  rw [ht] at hd
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) ha hb (J := 3*J) (by simp [hn]) (R := C z⁻¹*R)
  · simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (by simpa [initialCol,mul_assoc,mul_left_comm,mul_comm] using he)
  · rw [natDegree_C_mul (inv_ne_zero hz)]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 9 ∨ 10 ≤ i by omega) with rfl|hl
    · exact he'.trans (zero_mul _)
    exact (degree_lt_iff_coeff_zero R 10).mp hr i hl
  · simpa only [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]
      using! dvd_mul_of_dvd_right hd (C z⁻¹)

end J2.TwentyOne
