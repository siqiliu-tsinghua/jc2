module

public import J2.Seven360.Fourth.Finish
public import J2.Seven360.Fourth.Diagonal.Parity

/-! # Dependence of the seventh angle ratio on the sixth -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


open Check OneSixtyEight.Seven TwoTwentyEight.Angular

variable [CharZero K] {σ τ : ℕ → K}

def ratio6 (σ : ℕ → K) := Check.value σ 269/Check.value σ 257

def ratio7 (σ : ℕ → K) := Check.value σ 271/Check.value σ 257

set_option maxHeartbeats 700000 in
theorem angle_shape {x y z : K}
    (hp : Horner.val x angleCoef = 0)
    (hy : Horner.val x [754056]*y+Horner.val x l6Coef = 0)
    (hz : Horner.val x [1508112]*z+Horner.val x l7Coef = 0) :
    13*z*x^3 = 232*x^4-180*y*x^3-79*y^2*x^2+156*y^3*x-48*y^4 := by
  norm_num [Horner.val,angleCoef,l6Coef,l7Coef] at hp hy hz
  have ey : y = (604800+739440*x-70002*x^2-94016*x^3+3211*x^4)/754056 := by
    linear_combination hy/754056
  have ez : z = (2142720+249840*x-542448*x^2-787015*x^3+26936*x^4)/1508112 := by
    linear_combination hz/1508112
  rw [ey,ez]
  apply mul_left_cancel₀ (by norm_num : (754056:K)^4 ≠ 0)
  linear_combination (30193659633072*x^11 - 2635038571054656*x^10 + 73407561322652544*x^9 -
    543331241383480992*x^8 - 3243941052289846272*x^7 + 3497986138836241728*x^6 +
    40571991262431546048*x^5 + 123685242191224822656*x^4 - 21533581136147696640*x^3 +
    197946978848529120000*x^2 - 80144152268544000000*x - 58071715430400000000)*hp

theorem Sample.shape (x : Sample M A N H L z ε J d σ) :
    13*ratio7 σ = 232-180*ratio6 σ-79*(ratio6 σ)^2+156*(ratio6 σ)^3-48*(ratio6 σ)^4 := by
  have hs := saturated x.frame x.same
  have h₁ := hs.identity angle_ok
  have h₂ := hs.identity l6_ok
  have h₃ := hs.identity l7_ok
  rw [Horner.encode_eval] at h₁
  rw [Horner.linear_eval] at h₂ h₃
  have hn : Check.value σ 257 ≠ 0 := x.frame.fourth
  unfold ratio6 ratio7
  field_simp
  linear_combination angle_shape h₁ h₂ h₃

theorem Sample.delta (x : Sample M A N H L z ε J d σ) : ratio7 σ ≠ (ratio6 σ)^2 := by
  have hn : Check.value σ 257 ≠ 0 := x.frame.fourth
  have hd : Check.value σ 263*Check.value σ 271 ≠ Check.value σ 269*Check.value σ 269 := x.frame.det
  rw [← x.same] at hd
  intro he
  unfold ratio6 ratio7 at he
  field_simp at he
  exact hd (by linear_combination he)

end Fourth

end J2.Seven360
