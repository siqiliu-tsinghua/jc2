module

public import J2.Triple.Mother
public import J2.Local.Corrections

/-! # Building corrections at every possible level above 23 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple
variable {K : Type*} [Field K] {P Q V : Plane K} {α p q J : K} {a b B : ℤ}
    {g : Polynomial K}

theorem Pair.fp (h : Pair P Q α p q J) :
    Layer 0 1 12 P 12 (Polynomial.C p*mother α^3) :=
  layer_border h.first (scaled_ne h.pn _ _) _

theorem Pair.fq (h : Pair P Q α p q J) :
    Layer 0 1 16 Q 16 (Polynomial.C q*mother α^4) :=
  layer_border h.second (scaled_ne h.qn _ _) _

theorem Pair.fj (h : Pair P Q α p q J) :
    Layer 0 1 28 (localJac 12 16 P Q) 3 (Polynomial.C J) := by
  rw [h.equation]
  have ht := top_C_X_pow (inward 0 1) h.jn 25
  have hl := layer_of_top ht 28
  have hmono : IsWeightedHomogeneous (inward 0 1) (C J * x K^25) (↑(25:ℕ)*inward 0 1 0) :=
    by simpa [nsmul_eq_mul] using ((isWeightedHomogeneous_X K (inward 0 1) 0).pow 25).C_mul J
  rw [hmono.weightedHomogeneousComponent_same,map_mul,map_pow,col_x,col_C,one_pow,mul_one] at hl
  exact hl

theorem Pair.jbound (h : Pair P Q α p q J) (w : Weight) :
    Bound w (localJac 12 16 P Q) (25*w 0) := by
  rw [h.equation]
  exact (top_C_X_pow w h.jn 25).bound

theorem represent (hb : 23 < B) (ht : B ≤ 48) (hd : (4:ℤ) ∣ B) :
    ∃ i j : ℕ, B = i*12+j*16 ∧ (B < 48 ∨ j = 0) := by
  have : B = 24 ∨ B = 28 ∨ B = 32 ∨ B = 36 ∨ B = 40 ∨ B = 44 ∨ B = 48 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,0,by decide⟩
  · exact ⟨1,1,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨3,0,by decide⟩
  · exact ⟨2,1,by decide⟩
  · exact ⟨1,2,by decide⟩
  · exact ⟨4,0,by decide⟩

variable [CharZero K]

theorem Pair.correct (h : Pair P Q α p q J) (hab : b ≤ a)
    (hp : Bound (dir b a) P (12*a)) (hq : Bound (dir b a) Q (16*a))
    (hb : 23 < B) (ht : B ≤ 48) (hg : g ≠ 0)
    (hr : RowRel 12 B (Polynomial.C p * mother α ^ 3) g) :
    ∃ V : Plane K, Layer 0 1 48 V B g ∧
      Bound (inward 0 1) (localJac 12 48 P V) (-26) ∧
      Bound (dir b a) (localJac 12 48 P V) (25*b+32*a) := by
  obtain ⟨i,j,hij,hj⟩ := represent hb ht (row_multiple h.an h.pn hg hr)
  have hrq := h.fp.rel h.fq h.fj (by decide)
  have hrp : RowRel 12 12 (Polynomial.C p * mother α ^ 3)
      (Polynomial.C p * mother α ^ 3) := rfl
  have hr' := (hrp.pow i).mul (hrq.pow j)
  have hl := (h.fp.pow i).mul (h.fq.pow j)
  rw [← hij] at hr' hl
  obtain ⟨c,hc,he⟩ := hr.unique hr' (by decide) (scaled_ne h.pn _ _) hg (hl.ne (by decide))
  have hl' := (hl.pad ht).C_mul hc
  rw [← he] at hl'
  refine ⟨_,hl',?_,?_⟩
  · rcases hj with hlt|hz
    · have hh := bound_correction hij ht (a := 0)
        (show Bound (inward 0 1) P (12*0) from bound_horizontal _)
        (show Bound (inward 0 1) Q (16*0) from bound_horizontal _) (h.jbound _) c
      exact hh.mono (by rw [inward_zero]; omega)
    · rw [localJac_correction hij ht,hz,Nat.cast_zero,map_zero,zero_mul,mul_zero,mul_zero,mul_zero]
      exact bound_zero _ _
  · have hh := bound_correction hij ht hp hq (h.jbound _) c
    apply hh.mono
    rw [dir_zero]
    linear_combination mul_nonneg (show 0 ≤ 48-B by omega) (sub_nonneg.mpr hab)

end J2.Triple
