module

public import J2.Seventeen.Moments
public import J2.Seventeen.Spacing

/-! # Proportions between the moments on neighboring diagonals -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {M : ℕ → ℕ → K}

namespace Column

variable [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
    (t : Moments m γ P Q M) (a : Site P Q f g s u J)
include h t a

theorem variation (hi : i ≤ 8) (he : k+(j+51) = 3*i+33)
    (hk : k = 1 ∨ k = 2) (hs : k = 2 → row 34 1 P = 0) :
    Amplitude (border (ramify 34 P)^2)
      (border (ramify 34 P)*(X^j*row 51 k Q)-row 34 k P*(X^j*border (ramify 51 Q))) (M i j) := by
  have hv := (h.next t a hi he).amplitude (by omega) (by decide) a.term.da hk hs
  rwa [coeffX_vertical_mul,map_mul,border_vertical] at hv

theorem next₁ {w c : K} (hw : Move (border (ramify 34 P)) (border (ramify 51 Q))
    (row 34 1 P) (row 51 1 Q) w c) (hi : i ≤ 8) (he : 1+(j+51) = 3*i+33) :
    2*M i j = -(2*(j:K)+5)*w*M i (j+1) := by
  apply hw.read (by rw [a.term.da]; decide)
  · exact h.edge t a hi (by omega)
  exact h.variation t a hi he (Or.inl rfl) (by intro; contradiction)

theorem next₂ {z v c : K} (hs : row 34 1 P = 0)
    (hv : Flow (border (ramify 34 P)) (border (ramify 51 Q))
      (row 34 2 P) (row 51 2 Q) z v c)
    (hi : i ≤ 8) (he : 2+(j+1+51) = 3*i+33) :
    M i (j+1) = -((j:K)+1)*z*M (i-1) j-((j:K)+5)*v*M i (j+3) := by
  apply hv.read (by rw [a.term.da]; decide) (by rw [a.term.da,a.term.db]; omega)
  · exact h.edge t a (by omega) (by omega)
  · exact h.edge t a hi (by omega)
  exact h.variation t a hi he (Or.inr rfl) (fun _ => hs)

theorem nonzero : M 6 0 ≠ 0 ∧ M 7 3 ≠ 0 := by
  rw [h.diagonal t a (by decide : 6 ≤ 8) (j := 0) rfl,
    h.diagonal t a (by decide : 7 ≤ 8) (j := 3) rfl]
  exact ⟨mul_ne_zero a.term.unit a.jet.sixth,mul_ne_zero a.term.unit a.jet.seventh⟩

theorem paired {c : K} (hc : c ≠ 0) (h₁ : M 7 2 = c*M 6 0)
    (h₂ : M 8 5 = 2*c*M 7 3) : False := by
  obtain ⟨w,b,hw⟩ := a.move
  have r₁ := h.next₁ t a hw (by decide : 7 ≤ 8) (j := 2) rfl
  have r₂ := h.next₁ t a hw (by decide : 8 ≤ 8) (j := 5) rfl
  norm_num [h₁,h₂] at r₁ r₂
  have he : 5*M 6 0*M 8 6 = 6*(M 7 3)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hc)
    linear_combination 5*M 8 6*r₁ - 3*M 7 3*r₂
  rw [h.diagonal t a (by decide : 6 ≤ 8) (j := 0) rfl,
    h.diagonal t a (by decide : 7 ≤ 8) (j := 3) rfl,
    h.diagonal t a (by decide : 8 ≤ 8) (j := 6) rfl] at he
  apply a.jet.paired
  apply mul_left_cancel₀ (pow_ne_zero 2 a.term.unit)
  linear_combination he

theorem quiet (hz : M 7 2 = 0) : row 34 1 P = 0 := by
  obtain ⟨w,b,hw⟩ := a.move
  have r := h.next₁ t a hw (by decide : 7 ≤ 8) (j := 2) rfl
  norm_num [hz] at r
  have he : w = 0 := r.resolve_right (h.nonzero t a).2
  rw [hw.first,he,map_zero,zero_mul]

theorem corrected {d : K} (hz : M 7 2 = 0) (hr : M 7 1 = 0)
    (ht : M 8 4 = d*M 7 3) :
    ∃ z v c : K, Flow (border (ramify 34 P)) (border (ramify 51 Q))
      (row 34 2 P) (row 51 2 Q) z v c ∧
      z*s.coeff 6+5*v*s.coeff 7 = 0 ∧ d*s.coeff 7 = -4*z*s.coeff 7-8*v*s.coeff 8 := by
  have hs := h.quiet t a hz
  obtain ⟨z,v,c,hv⟩ := a.flow hs
  have r₁ := h.next₂ t a hs hv (by decide : 7 ≤ 8) (j := 0) rfl
  have r₂ := h.next₂ t a hs hv (by decide : 8 ≤ 8) (j := 3) rfl
  norm_num [hr,ht] at r₁ r₂
  rw [h.diagonal t a (by decide : 6 ≤ 8) (j := 0) rfl,
    h.diagonal t a (by decide : 7 ≤ 8) (j := 3) rfl] at r₁
  rw [h.diagonal t a (by decide : 7 ≤ 8) (j := 3) rfl,
    h.diagonal t a (by decide : 8 ≤ 8) (j := 6) rfl] at r₂
  refine ⟨z,v,c,hv,?_,?_⟩ <;> apply mul_left_cancel₀ a.term.unit
  · linear_combination r₁
  linear_combination r₂

end Column

end J2.Seventeen
