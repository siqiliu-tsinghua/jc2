module

public import J2.TwentyThree.Moments
public import J2.TwentyThree.Variation

/-! # The nonzero second moment and the obstruction from the fifth moment -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Residue GD
open Seventeen (ramify row_le row_entry row_gap weight_y ramify_y Move Moments)

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {M : ℕ → ℕ → K}

namespace Values

variable [CharZero K] (h : Values P Q M) (a : Site P Q f g s u J)
include h a

omit [CharZero K] in
theorem next₁ {w c : K} (hw : Move (border (ramify 46 P)) (border (ramify 69 Q))
    (Seventeen.row 46 1 P) (Seventeen.row 69 1 Q) w c)
    (hi : i ≤ 10) (he : 1+(j+69) = 3*i+45) :
    2*M i j = -(2*(j:K)+5)*w*M i (j+1) := by
  apply hw.read (by rw [a.term.da]; decide)
  · exact h.edge a hi (by omega)
  have hv := (h.next a hi he).amplitude (by decide) (by decide) a.term.da
    (Or.inl rfl) (by intro; contradiction)
  rwa [coeffX_vertical_mul,map_mul,border_vertical] at hv

theorem nonzero : M 8 0 ≠ 0 ∧ M 9 3 ≠ 0 := by
  rw [h.diagonal a (by decide : 8 ≤ 10) (j := 0) rfl,
    h.diagonal a (by decide : 9 ≤ 10) (j := 3) rfl]
  exact ⟨mul_ne_zero a.term.unit a.jet.eighth,mul_ne_zero a.term.unit a.jet.ninth⟩

theorem paired {c : K} (hc : c ≠ 0) (h₁ : M 9 2 = c*M 8 0)
    (h₂ : M 10 5 = 2*c*M 9 3) : False := by
  obtain ⟨w,b,hw⟩ := a.move
  have r₁ := h.next₁ a hw (by decide : 9 ≤ 10) (j := 2) rfl
  have r₂ := h.next₁ a hw (by decide : 10 ≤ 10) (j := 5) rfl
  norm_num [h₁,h₂] at r₁ r₂
  have he : 5*M 8 0*M 10 6 = 6*(M 9 3)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hc)
    linear_combination 5*M 10 6*r₁ - 3*M 9 3*r₂
  rw [h.diagonal a (by decide : 8 ≤ 10) (j := 0) rfl,
    h.diagonal a (by decide : 9 ≤ 10) (j := 3) rfl,
    h.diagonal a (by decide : 10 ≤ 10) (j := 6) rfl] at he
  apply a.jet.paired
  apply mul_left_cancel₀ (pow_ne_zero 2 a.term.unit)
  linear_combination he

theorem quiet (hz : M 9 2 = 0) : Seventeen.row 46 1 P = 0 := by
  obtain ⟨w,b,hw⟩ := a.move
  have r := h.next₁ a hw (by decide : 9 ≤ 10) (j := 2) rfl
  norm_num [hz] at r
  have he : w = 0 := r.resolve_right (h.nonzero a).2
  rw [hw.first,he,map_zero,zero_mul]

end Values

structure Profile (M : ℕ → ℕ → K) : Prop where
  first : M 8 0 ≠ 0
  gap : M 8 1 = 0
  second : M 9 2 ≠ 0
  paired : ∀ c : K, c ≠ 0 → M 9 2 = c*M 8 0 → M 10 5 = 2*c*M 9 3 → False

theorem Column.profile [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
    (t : Moments m γ P Q M) : Profile M := by
  obtain ⟨_,_,_,a⟩ := h.marked.site
  have v := h.values t
  refine ⟨(v.nonzero a).1,v.early a (by decide) (by decide) (by decide),?_,
    fun _ => v.paired a⟩
  intro hz
  apply h.marked.tilt
  rw [v.quiet a hz,coeff_zero]

end J2.TwentyThree
