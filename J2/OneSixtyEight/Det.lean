module

public import J2.Moment.Free

/-! # The determinant of three moments at the sevenfold corner -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneSixtyEight.Seven
open Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q Z : Plane K}
  {a b c : Polynomial K} {J : K}

theorem determinant (hp : (slice P 8).eval 0 = 1)
    (hj : Order P Q 24 36 1)
    (ha : Mark P Q 8 a) (hb : Mark P (y K*Q) 8 b) (hc : Mark P (y K*(y K*Q)) 8 c)
    (h₁ : a.natDegree ≤ 15) (h₂ : b.natDegree ≤ 17) (h₃ : c.natDegree ≤ 19)
    (hn : a.coeff 15 ≠ 0) : a.coeff 15*c.coeff 19 = b.coeff 17*b.coeff 17 := by
  have hs : Power P Q 24 36 1 := ⟨_,_,1,by rw [pow_one],rfl,hj⟩
  obtain ⟨G,hp',hw⟩ := ha.locate (by decide) hp hs (by decide) hn (by decide)
    (by decide : 0 < 3) (by decide)
  have ha' := ha.shift (by decide) G
  have hb' := ha.next hb (by decide) G
  have hc' := ha.third hb hc (by decide) G
  have hw' : Bound (inward 3 1) (move G Q) (-36) := by
    have ha'' : Mark (move G P) (move G Q^1) 8 a := by rw [pow_one]; exact ha'
    exact ha''.companion (by decide) hp' (hj.map (moveY G))
      (by decide) (by decide) (by decide : 0 < 3) rfl hw
  obtain ⟨hd,he⟩ := ha'.rows hb' (by decide) hp' (by decide : 0 < 3)
    hw (r := 36) hw' (by decide : 15+3*(8-1) ≤ 36)
  have hf : Bound (inward 3 1) (y K*(y K*move G Q)) (-42) :=
    ((bound_y _ _).mul ((bound_y _ _).mul hw')).mono (by decide)
  have ht := hc'.divides (by decide) hp' (by decide : 0 < 3) hw (r := 42) hf
    (by decide : 15+3+3+3*(8-1) ≤ 42)
  exact det_coeff (i := 2) h₁ h₂ h₃ (det_dvd hd he ht) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem degree (hz : Box Z 7 19) (hw : Bound (inward 1 2) Z (-14)) {d i : ℕ}
    (hd : 19 ≤ d+2*i) : (slice (Moment.turn 7 19 Z) i).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro u hu
  rw [slice_coeff]
  by_contra hn
  obtain ⟨t,ht,he⟩ := Moment.turn_hit (P := Z) (m := 7) (M := 19) (d := idx u i) (mem_support_iff.mpr hn)
  have hh := hw _ ht
  have hx := hz.left _ ht
  have hy := hz.right _ ht
  rw [idx_eq_iff] at he
  rw [wt_inward] at hh
  rw [wt_axis] at hx hy
  omega

theorem constraint (hp : Box P 8 24) (hq : Box Q 12 36) (ht : (slice P 24).eval 0 = 1)
    (he : localJac 8 12 P Q = C J*x K^17)
    (hz : Box Z 7 19) (hw : Bound (inward 1 2) Z (-14))
    (hZ : x K^8 ∣ y K^7*Q-P*Z) (hn : entry Z 5 4 ≠ 0) :
    entry Z 5 4*entry Z 7 0 = entry Z 6 2*entry Z 6 2 := by
  have hj : Order (Moment.turn 8 24 P) (Moment.turn 12 36 Q) 24 36 1 := by
    refine ⟨C (-J)*y K^2,?_⟩
    change localJac 24 36 _ _ = x K^59 * _
    have ht' := hp.turn_eqn hq he (j := 2) (by decide)
    change localJac 24 36 _ _ = C (-J)*x K^59*y K^2 at ht'
    rw [ht']; ring
  obtain ⟨a,b,c⟩ := read_three hp hq hz (by decide) rfl (h := 7) rfl hZ
  have hd := determinant (hp.turn_top ht) hj a b c
    (degree hz hw (by decide)) (degree hz hw (by decide)) (degree hz hw (by decide))
  simp only [slice_coeff,hz.read (show 5+2=7 from rfl) (show 4+15=19 from rfl),
    hz.read (show 6+1=7 from rfl) (show 2+17=19 from rfl),
    hz.read (show 7+0=7 from rfl) (show 0+19=19 from rfl)] at hd
  exact hd hn

end J2.OneSixtyEight.Seven
