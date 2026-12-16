module

public import J2.ThreeTwentyNine.Eight
public import J2.FourLights.Moments
public import J2.FourLights.Layers
public import J2.FourLights.Quartic

/-! # The last twelvefold configuration over the slope-six crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem thirtyFourth (g : Routed P Q H z 2 3 90 18 90 18 6 1 18 5 12 ⟨90,18,[]⟩) : False := by
  obtain ⟨U,V,R,f,J,t,hn⟩ := MomentOrder.full_index g.toBranch (γ := 7) rfl rfl (l := 3)
    (by decide) (by decide) (by decide +kernel) (i := 3) (by decide +kernel)
  obtain ⟨A,B,L,c,h,h₁,h₂⟩ := FourLights.moments t hn
  obtain ⟨F,hF,hz⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hF
  obtain ⟨G,hd,he,hc⟩ := h.quartic hF hz
  apply FourLights.slope hd he hc
  have hh := congrArg (fun H : K[X] => H.coeff 17) (h.flat h₁ h₂)
  rw [FourLights.row_entry h.tie.first,show 2+2*(2*8) = 3*0+2*17 from rfl,
    entry_zoom 2 (by decide),entry,← border_coeff,h.first,hF,mul_pow,← pow_mul,
    show 17 = 1+8*2 from rfl,coeff_X_pow_mul,sq,FourLights.row] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    tsub_self,coeff_zero] at hh
  have ht : F.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) ht)
  linear_combination hh

end J2.ThreeTwentyNine
