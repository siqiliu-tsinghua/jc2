module

public import J2.DoubleNine.Clock
public import J2.DoubleNine.Hermite
public import J2.Path.Apply

/-! # The clock and the two Hermite values are incompatible -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial

variable {K : Type*} [Field K] {x₁ x₂ z δ e p q r : K} {L U A : K[X]} {j u v : K}

/-- Squaring here makes no choice of sign at either position. -/
theorem eliminate (he : e ≠ 0) (hz : z = x₁-x₂)
    (hp : δ*x₁^2 = p*e^2) (hq : δ*x₂^2 = q*e^2) (hr : δ*z^2 = r*e^2) :
    (r-p-q)^2-4*p*q = 0 := by
  subst z
  have ht : (r-p-q)*e^2 = -2*δ*x₁*x₂ := by linear_combination -hr+hp+hq
  apply mul_right_cancel₀ (pow_ne_zero 4 he)
  rw [zero_mul]
  calc
    _ = ((r-p-q)*e^2)^2-4*(p*e^2)*(q*e^2) := by ring
    _ = 0 := by rw [ht,← hp,← hq]; ring

def test (t b : K) := 2500*t^7 - 66500*t^6*b + 741825*t^5*b^2 - 4480980*t^4*b^3 +
  15751806*t^3*b^4 - 32015396*t^2*b^5 + 34485969*t*b^6 - 14860800*b^7

variable [CharZero K]

set_option maxHeartbeats 1000000 in
theorem Equation.test_zero (h : Equation L U A j) (hu : u ≠ 0) (hv : v ≠ 0)
    (hl : L = (X-C u)*(X-C v)) :
    test ((u+v)^2) (u*v) = 0 := by
  have hn : U.eval 0 ≠ 0 := by
    intro hh
    apply h.nz
    rw [← h.origin hl,hh]
    ring
  have hs := eliminate hn (h.hermite hl) (δ := 4*(u-v))
    (p := v^5*(28*u-10*v)^2) (q := -(u^5*(28*v-10*u)^2)) (r := 100*(u-v)^7)
    (by linear_combination v^4*(28*u-10*v)^2*h.square hu hl)
    (by linear_combination -u^4*(28*v-10*u)^2*h.square hv (hl.trans (mul_comm _ _)))
    (by ring)
  unfold test
  linear_combination hs / 16

set_option maxHeartbeats 700000 in
theorem disjoint {t b : K} (hb : b ≠ 0) (h : obstruction t b = 0) (g : test t b = 0) :
    False := by
  apply mul_ne_zero (by norm_num : (44727042289934016000:K) ≠ 0) (pow_ne_zero 10 hb)
  unfold obstruction at h
  unfold test at g
  linear_combination
    (-841578446215647500*t^6 + 17945318351704223500*t^5*b -
      155040456428397882675*t^4*b^2 + 690557962999405493820*t^3*b^3 -
      1660463358373456889754*t^2*b^4 + 2022187144281378206764*t*b^5 -
      949401018348216099171*b^6)*h +
    (1683156892431295*t^3 - 12326440209370317*t^2*b + 25866953250643530*t*b^2 -
      3009733142895*b^3)*g

variable [IsAlgClosed K] {P Q H : Plane K} {c d w : K}

theorem Model.impossible (h : Model P Q L c d) : False := by
  obtain ⟨U,A,j,g⟩ := h.equation
  obtain ⟨u,v,hu,hv,huv,hl⟩ := h.marks
  obtain ⟨S,hs⟩ := h.clock
  rw [hl] at hs
  exact disjoint (mul_ne_zero hu hv) (obstruction_zero hu hv huv hs) (g.test_zero hu hv hl)

theorem exclude (g : Routed P Q H w 3 4 63 21 63 21 7 2 21 5 9 ⟨63,21,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := model g.toBranch
  exact h.impossible

end J2.DoubleNine
