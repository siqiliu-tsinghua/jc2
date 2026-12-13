module

public import J2.Moment.Free

/-! # The mixed determinant for the sevenfold corner

The two polynomial quotients are truncated before the corner is turned.
Equality forces a common translation. Its quadratic coefficient cancels
from the two next moments, including when the translation is nonzero.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneSixtyFive.Seven
open Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q A B U V : Plane K}
  {a b d e : Polynomial K} {J : K}

theorem determinant (hu : (slice U 9).eval 0 = 1) (hv : (slice V 15).eval 0 = 1)
    (hj : Order V U 45 27 1)
    (hb : Mark V (U^2) 15 b) (ha : Mark V (y K*U^2) 15 a)
    (hd : Mark U V 9 d) (he : Mark U (y K*V) 9 e)
    (h₁ : ∀ j, 12 < j → b.coeff j = 0) (h₂ : ∀ j, 21 < j → d.coeff j = 0) :
    b.coeff 11 = 0 ∧
      (b.coeff 12 ≠ 0 → b.coeff 12*e.coeff 23 = a.coeff 14*d.coeff 21) := by
  refine ⟨hb.zero_unit (by decide) hv (hj.power 2) (by decide) (by decide),fun hn => ?_⟩
  obtain ⟨G,hv',hw⟩ := hb.locate (by decide) hv (hj.power 2) (by decide) hn (by decide)
    (by decide : 0 < 3) (by decide)
  have hb' := hb.shift (by decide) G
  have ha' := hb.next ha (by decide) G
  rw [map_pow] at hb' ha'
  have hw' := hb'.companion (by decide) hv' (hj.map (moveY G)) (by decide) (by decide)
    (by decide : 0 < 3) rfl hw
  have hu' := pure_border (hd.shift (by decide) G).height
    (by rw [move,hd.height.slice_moveY,hu]) (by decide : 0 < 3) hw'
  have hw₂ : Bound (inward (↑(3:ℕ)) 1) (move G U^2) (-(↑(54:ℕ):ℤ)) :=
    (hw'.pow 2).mono (by decide)
  obtain ⟨h₃,h₄⟩ := hb'.rows ha' (by decide) hv' (by decide : 0 < 3) hw hw₂
    (by decide : 12+3*(15-1) ≤ 54)
  obtain ⟨h₅,h₆⟩ := (hd.shift (by decide) G).rows (hd.next he (by decide) G)
    (by decide) hu' (by decide : 0 < 3) hw' (r := 45) hw (by decide : 21+3*(9-1) ≤ 45)
  have h₇ := Moment.row_coeff h₃ h₁ h₄ (by decide : 2 < 3)
  have h₈ := Moment.row_coeff h₅ h₂ h₆ (by decide : 2 < 3)
  change a.coeff 14+G.coeff 2*b.coeff 12 = 0 at h₇
  change e.coeff 23+G.coeff 2*d.coeff 21 = 0 at h₈
  linear_combination b.coeff 12*h₈-d.coeff 21*h₇

theorem mixed (hp : Box P 9 27) (hq : Box Q 15 45)
    (ht : (slice P 27).eval 0 = 1) (hs : (slice Q 45).eval 0 = 1)
    (he : localJac 9 15 P Q = C J*x K^22)
    (ha : Box A 5 15) (hb : Box B 8 24)
    (hwa : Bound (inward 2 5) A (-26)) (hwb : Bound (inward 2 5) B (-40))
    (hA : x K^6 ∣ y K^6*P^2-Q*A) (hB : x K^9 ∣ y K^6*Q-P*B) :
    entry A 4 4 = 0 ∧
      (entry A 4 3 ≠ 0 → entry A 4 3*entry B 8 1 = entry A 5 1*entry B 7 3) := by
  have hj : Order (Moment.turn 15 45 Q) (Moment.turn 9 27 P) 45 27 1 := by
    refine ⟨-(C (-J)*y K),?_⟩
    change localJac 45 27 _ _ = x K^71 * _
    have hh := hp.turn_eqn hq he (j := 1) (by decide)
    unfold localJac at hh ⊢
    simp only [pow_one,show ((↑(27:ℕ):ℤ)+↑(45:ℕ)-1).toNat = 71 by decide] at hh
    linear_combination -hh
  rw [pow_two] at hA
  have hh := Moment.read hq (hp.mul hp) ha (by decide) rfl rfl hA
  rw [hp.turn_mul hp,← pow_two] at hh
  obtain ⟨hd,he'⟩ := Moment.read hp hq hb (by decide) rfl rfl hB
  have hm := determinant (hp.turn_top ht) (hq.turn_top hs) hj hh.1 hh.2 hd he'
    (fun j hj => turn_gap ha (r := 26) hwa (by omega))
    (fun j hj => turn_gap hb (r := 40) hwb (by omega))
  simp only [slice_coeff,ha.read (show 4+1=5 from rfl) (show 4+11=15 from rfl),
    ha.read (show 4+1=5 from rfl) (show 3+12=15 from rfl),
    ha.read (show 5+0=5 from rfl) (show 1+14=15 from rfl),
    hb.read (show 7+1=8 from rfl) (show 3+21=24 from rfl),
    hb.read (show 8+0=8 from rfl) (show 1+23=24 from rfl)] at hm
  exact hm

end J2.OneSixtyFive.Seven
