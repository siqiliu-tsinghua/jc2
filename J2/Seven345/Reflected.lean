module

public import J2.SevenPair.Correction
public import J2.Moment.Paired
public import J2.Moment.Reflection

/-! # A common translation for the two reflected quotient tables -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Residue Poles Moment SevenPair TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q A B U V D : Plane K} {f a b c d : K[X]} {J : K}

/-- The two odd rows start six places after the corresponding even rows
once the same polynomial translation has been made on both sides. -/
theorem common_move (hu : (slice U 9).eval 0 = 1) (hv : (slice V 15).eval 0 = 1)
    (hj : Order V U 90 54 1)
    (ha : Mark V (D*U^2) 15 a) (hb : Mark V (y K*(D*U^2)) 15 b)
    (hc : Mark U (D*V) 9 c) (hd : Mark U (y K*(D*V)) 9 d) :
    X^24 ∣ a ∧ (a.coeff 24 ≠ 0 → X^42 ∣ c ∧
      ∃ G, X^30 ∣ b+G*a ∧ X^48 ∣ d+G*c) := by
  have hp : Power V (D*U^2) 90 108 1 := ⟨U,54,2,dvd_mul_left _ _,rfl,hj⟩
  refine ⟨X_pow_dvd_iff.mpr fun i hi => ha.zero_unit (by decide) hv hp
    (by decide) (by omega),fun hn => ?_⟩
  obtain ⟨G,hv',hw⟩ := ha.locate (by decide) hv hp (by decide) hn
    (by decide) (by decide : 0 < 6) (by decide)
  have ha' := ha.shift (by decide) G
  have hb' := ha.next hb (by decide) G
  have hc' := hc.shift (by decide) G
  have hd' := hc.next hd (by decide) G
  have hw' := ha'.companion (by decide) hv' (hj.map (moveY G)) (by decide) (by decide)
    (by decide : 0 < 6) rfl hw
  have hu' := pure_border hc'.height
    (by rw [move,hc.height.slice_moveY,hu]) (by decide : 0 < 6) hw'
  have hs : Bound (inward 6 1) (move G (D*U^2)) (-108) := by
    rw [map_mul,map_pow]
    exact ((nonpos _ _ _).mul (hw'.pow 2)).mono (by decide)
  have ht : Bound (inward 6 1) (move G (D*V)) (-90) := by
    rw [map_mul]
    exact ((nonpos _ _ _).mul hw).mono (by decide)
  have h₁ := (ha'.rows hb' (by decide) hv' (by decide : 0 < 6) hw (r := 108) hs
    (by decide : 24+6*(15-1) ≤ 108)).2
  obtain ⟨h₂,h₃⟩ := hc'.rows hd' (by decide) hu' (by decide : 0 < 6) hw' (r := 90) ht
    (by decide : 42+6*(9-1) ≤ 90)
  exact ⟨h₂,G,h₁,h₃⟩

abbrev rowA (A : Plane K) (i : ℕ) := slice (Moment.turn 5 30 A) i
abbrev rowB (B : Plane K) (i : ℕ) := slice (Moment.turn 8 48 B) i

structure Regular (P Q : Plane K) (f : K[X]) (J : K) : Prop extends TwoEnds 18 P Q f J where
  leftCap : Bound (axis 0) P 9
  rightCap : Bound (axis 0) Q 15

theorem Regular.reflected (h : Regular P Q f J) (s : Clearance 18 P Q A B) :
    X^24 ∣ rowA A 1 ∧ ((rowA A 1).coeff 24 ≠ 0 → X^42 ∣ rowB B 1 ∧
      ∃ G, X^30 ∣ rowA A 0+G*rowA A 1 ∧ X^48 ∣ rowB B 0+G*rowB B 1) := by
  have p : Box P 9 54 := ⟨h.leftCap,h.hp⟩
  have q : Box Q 15 90 := ⟨h.rightCap,h.hq⟩
  have w : Box (both K) 0 12 := by
    refine ⟨?_,both_monic.bound⟩
    rw [both,span,map_pow,map_mul,map_sub,map_one,vertical_X]
    have hy : Bound (axis 0) (y K) 0 := bound_y K _
    exact ((hy.mul (hy.sub (by simpa using bound_C (axis 0) (1:K)))).pow 6).mono (by decide)
  have hA := s.divA
  rw [pow_two] at hA
  have ha := q.read_pair (w.mul (p.mul p)) s.boxA (by decide) rfl rfl hA
  have hb := p.read_pair (w.mul q) s.boxB (by decide) rfl rfl s.divB
  rw [w.turn_mul (p.mul p),p.turn_mul p,← pow_two] at ha
  rw [w.turn_mul q] at hb
  exact common_move (p.turn_top h.top) (q.turn_top h.other)
    (Data.seven_order (m := 18) p q h.equation) ha.1 ha.2 hb.1 hb.2

end J2.Seven345
