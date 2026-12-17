module

public import J2.SevenTen.Nonzero
public import J2.SevenTen.Cancel
public import J2.GD.Jet.Truncate
public import J2.Path.Apply

/-! # Excluding the tenfold root of ratio 5 to 7 at degree 315 -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open Polynomial J2.SevenTen.Grid

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem exclude {f g e b d w a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {J : K}
    (h : Angle f g e b d w J) (s : Ratios f g e b d w a₀ a₁ a₂ b₀ b₁ b₂)
    (t : Either a₀ a₁ a₂ b₀ b₁ b₂) : False := by
  obtain ⟨k,hk,hd⟩ := GD.jet_truncate 1 (by decide : 0 < 5) (by decide : 0 < 36)
    (show f.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,h.f0])
  have hn := Certificate.nonzero h.df h.dg h.f0 h.g0 h.jn h.head hk hd
  obtain ⟨H,G,l,μ,a,r,he,hu,hv⟩ := h.expand hk
  obtain ⟨hz,halt⟩ := he.necessary s t hn.square
  have ha := he.active h.slope hn.nu hu hv hz
  rcases halt with h₁|h₂
  · rw [hu,coeff_C_mul] at h₁
    exact mul_ne_zero ha hn.direction h₁
  rw [Grid.eliminate hu hv,hz,mul_zero,add_zero] at h₂
  exact mul_ne_zero (pow_ne_zero 2 ha) hn.last h₂

theorem eleventh (g : Routed P Q H z 5 7 33 12 33 12 3 1 3 2 10 ⟨33,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,h,s,r⟩ := input g.toBranch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := Grid.normalize (h.atTen (by decide)) s r
  exact exclude a b c

end J2.SevenTen
