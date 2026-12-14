module

public import J2.TwoFiftyTwo.Twenty.Clear
public import J2.Moment.Reflection

/-! # Degree six for the first numerator and the Hankel minor -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Moment Light

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {a c d : Polynomial K}

def minor (Z : Plane K) : Polynomial K :=
  coeffX Z 5*coeffX Z 7-coeffX Z 6*coeffX Z 6

theorem orders (h : Mark P Q 8 a) (t : Mark P (y K*Q) 8 c)
    (u : Mark P (y K*(y K*Q)) 8 d) (he : (slice P 8).eval 0 = 1)
    (hp : Deep 3 24 (Moment.move G P)) (hq : Deep 3 36 (Moment.move G Q)) :
    X^15 ∣ a ∧ X^36 ∣ a*d-c*c := by
  have h₀ := h.shift (by decide) G
  have h₁ := h.next t (by decide) G
  have h₂ := h.third t u (by decide) G
  have ht : (slice (Moment.move G P) 8).eval 0 = 1 := by
    rw [Moment.move,h.height.slice_moveY,he]
  have hb := pure_border h₀.height ht (by decide : 0 < 3) hp
  obtain ⟨ha,hc⟩ := h₀.rows h₁ (by decide) hb (by decide : 0 < 3) hp
    (r := 36) (d := 15) hq (by decide)
  have hd : X^(15+3+3) ∣ d+G*c+G*(c+G*a) := by
    apply h₂.divides (by decide) hb (by decide : 0 < 3) hp (r := 42) _ (by decide)
    exact (bound_y _ _).mul ((bound_y _ _).mul hq)
  exact ⟨ha,det_dvd ha hc hd⟩

theorem det_degree (hz : Moment.Box Z 7 21)
    (ht : X^36 ∣ slice (Moment.turn 7 21 Z) 2*slice (Moment.turn 7 21 Z) 0-
        slice (Moment.turn 7 21 Z) 1*slice (Moment.turn 7 21 Z) 1) :
    (minor Z).natDegree ≤ 6 := by
  have h₁ := hz.right.horizontal_degree 5
  have h₂ := hz.right.horizontal_degree 6
  have h₃ := hz.right.horizontal_degree 7
  unfold minor
  apply reflected_bound (m := 21+21) (n := 36)
  · exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add h₁ h₃))
      (natDegree_mul_le.trans (Nat.add_le_add h₂ h₂)))
  rw [reflect_sub,reflect_mul _ _ h₁ h₃,reflect_mul _ _ h₂ h₂,
    ← hz.reflection (by decide : 5 ≤ 7),← hz.reflection (by decide : 6 ≤ 7),
    ← hz.reflection (by decide : 7 ≤ 7)]
  exact ht

theorem Frame.degrees (h : Frame P Q L B δ J) (hz : Moment.Box Z 7 21)
    (he : x K^8 ∣ denom 2 B*Q-P*Z) :
    (coeffX Z 5).natDegree ≤ 6 ∧ (minor Z).natDegree ≤ 6 := by
  have hb : Moment.Box (denom 2 B*Q) 12 45 := (denom_box 2 B).mul h.q
  obtain ⟨ha,hc,hd⟩ := read_three h.p hb hz (by decide) rfl (h := 0) rfl
    (by rw [pow_zero,one_mul]; exact he)
  obtain ⟨G,hp,hq⟩ := h.infinity
  have hl : Deep 3 36 (Moment.move G (Moment.turn 12 45 (denom 2 B*Q))) := by
    apply hq.dvd
    have hh := (denom_box 2 B).turn_mul h.q
    norm_num only [Nat.reduceAdd] at hh
    rw [hh,map_mul]
    exact dvd_mul_left _ _
  obtain ⟨h₁,h₂⟩ := orders ha hc hd (h.p.turn_top h.top) hp hl
  exact ⟨hz.degree (i := 5) (d := 15) (by decide) h₁,det_degree hz h₂⟩

end J2.TwoFiftyTwo.Twenty
