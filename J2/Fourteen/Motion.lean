module

public import J2.Fourteen.Tail

/-! # Linearizing the second-order width test at the fourth root -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {f g w p R Z W : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

def turn (w : K[X]) := 11*w-4*GD.radial w
def lower (w : K[X]) := 3*w-GD.radial w
def slide (w : K[X]) := X*lower w

def motion (w : K[X]) (v c d : K) :=
  4*C v^2*lower (turn w) + 2*C v*C c*X*lower (turn w) +
    C c^2*X*lower (slide w) + 2*C d*slide w

theorem first_back (w : K[X]) (v : K) : back v 4 (w^4) = 4*C v*w^3*turn w := by
  rw [back,GD.radial,derivative_pow,turn,GD.radial]
  norm_num [map_ofNat]
  ring

theorem first_grad (w : K[X]) : grad (w^4) = 4*w^3*slide w := by
  rw [grad,GD.radial,derivative_pow,slide,lower,GD.radial]
  norm_num [map_ofNat]
  ring

theorem rows_motion (w Z : K[X]) (v c d : K) :
    checkRows (w^4) (back v 4 (w^4)) Z v c d =
      4*w^4*Z + 16*w^7*motion w v c d := by
  rw [checkRows,first_back,first_grad,motion]
  simp only [back,grad,lower,GD.radial,derivative_mul,derivative_pow,derivative_C,
    derivative_ofNat,Nat.cast_ofNat,map_ofNat]
  rw [turn,slide,lower,GD.radial]
  ring

variable [CharZero K]

theorem Packet.motion (h : Packet f W Z v c d) (hj : Jet 1 4 25 f w) :
    ∃ R, (∀ i, 1 ≤ i → R.coeff i = W.coeff 0 * (w^7).coeff (19+i)) ∧
      X^6 ∣ 7*Fourteen.motion w v c d+remainder w R := by
  obtain ⟨R,hr,he⟩ := h.tail hj
  refine ⟨R,hr,?_⟩
  have hu : Agree 25 (w^4) f := by simpa only [pow_one] using hj.congr
  have hv := (same_rows (hu.lower (by decide : 6 ≤ 25))).dvd h.low
  rw [rows_motion] at hv
  apply (xpow_cancel (show eval (0:K) (16*w^7 : K[X]) ≠ 0 by norm_num [hj.value])).mp
  rw [show 16*w^7*(7*Fourteen.motion w v c d+remainder w R) =
    7*(4*w^4*Z + 16*w^7*Fourteen.motion w v c d) + 4*w^4*(4*w^3*remainder w R-7*Z) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right he _)

end J2.Fourteen
