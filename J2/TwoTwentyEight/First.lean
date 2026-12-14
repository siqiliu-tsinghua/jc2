module

public import J2.TwoTwentyEight.Angle
public import J2.GD.PrimeTail

/-! # Excluding (171,228) by the third moment and the prime 19 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K}

theorem Full.impossible {p : ℕ} (h : Full P Q R f J p) (hp : p ≤ 8) : False := by
  have hmin := h.lower
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have hd := h.degree
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero)
    (show g ≠ 0 from fun he => hn (by rw [he,eval_zero])),natDegree_X_pow] at hd
  obtain ⟨S,hs⟩ := h.clock
  have hv := hs.prime_tail rfl (p := 19) rfl (by decide) (by decide) hg hn
    (by omega) (by omega) h.simple
  obtain ⟨_,_,_,d,cap,_⟩ := h.capped
  exact hv (d.stationary cap hg hn)

theorem first (h : Branch P Q H z 57 3 4 42 15 3 1 3 2 11) : False := by
  obtain ⟨_,_,_,_,_,d⟩ := Full.input (p := 4) h (by decide) rfl (by decide +kernel)
  exact d.impossible (by decide)

end J2.TwoTwentyEight
