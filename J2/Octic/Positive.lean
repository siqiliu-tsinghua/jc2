module

public import J2.Octic.Rows
public import J2.TwoTwentyFour.Seventh.Positive

/-! # The ten nonnegative coefficients in the eighth-root expansion -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

open TwoTwentyFour.Seventh (integrate)

structure Positive (Q : Plane K) (h a b c d e : Polynomial K)
    (g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K) : Prop where
  q9 : slice Q 9 = C g9
  q8 : slice Q 8 = 20*h + C g8
  q7 : slice Q 7 = 18*C g9*h + C g7
  q6 : slice Q 6 = 20*a + 16*C g8*h + 160*h^2 + C g6
  q5 : slice Q 5 = 18*a*C g9 + 20*d + 14*C g7*h + 126*C g9*h^2 + C g5
  q4 : slice Q 4 = 16*a*C g8 + 240*a*h + 20*b + 18*d*C g9 + 12*C g6*h + 96*C g8*h^2 + 640*h^3 + C g4
  q3 : slice Q 3 = 14*a*C g7 + 180*a*C g9*h + 18*b*C g9 + 16*d*C g8 + 160*d*h + 20*e + 10*C g5*h + 70*C g7*h^2 + 420*C g9*h^3 + C g3
  q2 : slice Q 2 = 40*a^2 + 12*a*C g6 + 128*a*C g8*h + 960*a*h^2 + 16*b*C g8 + 160*b*h + 20*c + 14*d*C g7 + 108*d*C g9*h + 18*e*C g9 + 8*C g4*h + 48*C g6*h^2 + 256*C g8*h^3 + 1280*h^4 + C g2
  q1 : slice Q 1 = 18*a^2*C g9 + 80*a*d + 10*a*C g5 + 84*a*C g7*h + 540*a*C g9*h^2 + 14*b*C g7 + 108*b*C g9*h + 18*c*C g9 + 12*d*C g6 + 64*d*C g8*h + 320*d*h^2 + 16*e*C g8 + 80*e*h + 6*C g3*h + 30*C g5*h^2 + 140*C g7*h^3 + 630*C g9*h^4 + C g1
  q0 : slice Q 0 = 160*a^2*h + 80*a*b + 36*a*d*C g9 + 8*a*C g4 + 48*a*C g6*h + 256*a*C g8*h^2 + 1280*a*h^3 + 12*b*C g6 + 64*b*C g8*h + 320*b*h^2 + 16*c*C g8 + 80*c*h + 40*d^2 + 10*d*C g5 + 28*d*C g7*h + 108*d*C g9*h^2 + 14*e*C g7 + 36*e*C g9*h + 4*C g2*h + 16*C g4*h^2 + 64*C g6*h^3 + 256*C g8*h^4 + 1024*h^5 + C g0

set_option maxHeartbeats 14000000 in
theorem positive [CharZero K] (g : Model Q h a b c d e J) :
    ∃ g9 g8 g7 g6 g5 g4 g3 g2 g1 g0, Positive Q h a b c d e g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 := by
  obtain ⟨g9,q9⟩ : ∃ g9 : K, slice Q 9 = C g9 := by
    suffices ∃ g9 : K, slice Q 9 = 0+C g9 from by simpa using this
    apply integrate
    have he := g.zero 16 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    exact he
  obtain ⟨g8,q8⟩ : ∃ g8 : K, slice Q 8 = 20*h + C g8 := by
    apply integrate
    have he := g.zero 15 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g7,q7⟩ : ∃ g7 : K, slice Q 7 = 18*C g9*h + C g7 := by
    apply integrate
    have he := g.zero 14 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g6,q6⟩ : ∃ g6 : K, slice Q 6 = 20*a + 16*C g8*h + 160*h^2 + C g6 := by
    apply integrate
    have he := g.zero 13 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g5,q5⟩ : ∃ g5 : K, slice Q 5 = 18*a*C g9 + 20*d + 14*C g7*h + 126*C g9*h^2 + C g5 := by
    apply integrate
    have he := g.zero 12 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g4,q4⟩ : ∃ g4 : K, slice Q 4 = 16*a*C g8 + 240*a*h + 20*b + 18*d*C g9 + 12*C g6*h + 96*C g8*h^2 + 640*h^3 + C g4 := by
    apply integrate
    have he := g.zero 11 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6,q5] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g3,q3⟩ : ∃ g3 : K, slice Q 3 = 14*a*C g7 + 180*a*C g9*h + 18*b*C g9 + 16*d*C g8 + 160*d*h + 20*e + 10*C g5*h + 70*C g7*h^2 + 420*C g9*h^3 + C g3 := by
    apply integrate
    have he := g.zero 10 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6,q5,q4] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g2,q2⟩ : ∃ g2 : K, slice Q 2 = 40*a^2 + 12*a*C g6 + 128*a*C g8*h + 960*a*h^2 + 16*b*C g8 + 160*b*h + 20*c + 14*d*C g7 + 108*d*C g9*h + 18*e*C g9 + 8*C g4*h + 48*C g6*h^2 + 256*C g8*h^3 + 1280*h^4 + C g2 := by
    apply integrate
    have he := g.zero 9 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6,q5,q4,q3] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g1,q1⟩ : ∃ g1 : K, slice Q 1 = 18*a^2*C g9 + 80*a*d + 10*a*C g5 + 84*a*C g7*h + 540*a*C g9*h^2 + 14*b*C g7 + 108*b*C g9*h + 18*c*C g9 + 12*d*C g6 + 64*d*C g8*h + 320*d*h^2 + 16*e*C g8 + 80*e*h + 6*C g3*h + 30*C g5*h^2 + 140*C g7*h^3 + 630*C g9*h^4 + C g1 := by
    apply integrate
    have he := g.zero 8 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6,q5,q4,q3,q2] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  obtain ⟨g0,q0⟩ : ∃ g0 : K, slice Q 0 = 160*a^2*h + 80*a*b + 36*a*d*C g9 + 8*a*C g4 + 48*a*C g6*h + 256*a*C g8*h^2 + 1280*a*h^3 + 12*b*C g6 + 64*b*C g8*h + 320*b*h^2 + 16*c*C g8 + 80*c*h + 40*d^2 + 10*d*C g5 + 28*d*C g7*h + 108*d*C g9*h^2 + 14*e*C g7 + 36*e*C g9*h + 4*C g2*h + 16*C g4*h^2 + 64*C g6*h^3 + 256*C g8*h^4 + 1024*h^5 + C g0 := by
    apply integrate
    have he := g.zero 7 (by decide)
    norm_num [Finset.sum_range_succ,p,g.high,g.right.top,q9,q8,q7,q6,q5,q4,q3,q2,q1] at he
    norm_num [derivative_mul,derivative_pow,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    linear_combination -he
  exact ⟨g9,g8,g7,g6,g5,g4,g3,g2,g1,g0,q9,q8,q7,q6,q5,q4,q3,q2,q1,q0⟩

end J2.Octic
