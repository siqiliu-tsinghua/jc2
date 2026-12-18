module

public import J2.Axis378.Eliminate
public import J2.Axis378.Edge

/-! # The obstruction from the first positive transverse term -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable [CharZero K] {D : Plane K}

theorem Rows.contradiction (h : Rows F U V D) (ht : entry D 13 0 ≠ 0)
    (hn : entry D 9 1 ≠ 0) (hb : entry F 3 7 ≠ 0) : False := by
  obtain ⟨hu,hv⟩ := h.last
  obtain ⟨u₁,v₁,_⟩ := h.stop (by decide : 13 < 14)
  obtain ⟨u₂,v₂,_⟩ := h.stop (by decide : 13 < 15)
  have ha : high F = 0 := by
    have hh := h.combine (by decide : 10 ≤ 13) (by decide)
    norm_num at hh
    rw [u₁,v₁,u₂,v₂,h.zero (by decide : 9 < 12),hv] at hh
    apply mul_right_cancel₀ ht
    linear_combination hh/2
  have hc : mid F = 0 := by
    have hh := h.combine (by decide : 10 ≤ 12) (by decide)
    norm_num at hh
    rw [ha,hu,hv,u₁,v₁,h.zero (by decide : 9 < 11)] at hh
    apply mul_right_cancel₀ ht
    linear_combination hh/5
  have he : low F = 0 := by
    have hh := h.combine (by decide : 10 ≤ 11) (by decide)
    norm_num at hh
    rw [ha,hc,hu,hv,h.zero (by decide : 9 < 10)] at hh
    apply mul_right_cancel₀ ht
    linear_combination hh/8
  have hh := h.combine (by decide : 10 ≤ 10) (by decide)
  rw [ha,hc,he] at hh
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (20:K) ≠ 0) h.shape.high) hb)
    (show defect U V D 9 ≠ 0 from h.flow.defect h.shape h.source hn)
  linear_combination -hh

theorem Model.impossible (h : Model F G R J) : False := by
  obtain ⟨U,V,hf⟩ := h.field
  have hs := h.extremes
  obtain ⟨hu,hv⟩ := hf.regular h.first hs.shift
  have hr : Rows F U V (x K*jac F G) := ⟨h.first,h.gap,hs.shift,hu,hv,hf⟩
  exact hr.contradiction ((entry_step _ 12 0).trans_ne hs.top)
    ((entry_step _ 8 1).trans_ne hs.next) h.corner

theorem exclude [IsAlgClosed K] (h : Branch P Q H z 126 2 3 105 21 21 4 21 17 5) : False := by
  obtain ⟨_,_,_,_,hm⟩ := model h
  exact hm.impossible

end J2.Axis378
