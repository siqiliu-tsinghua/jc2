module

public import J2.Poles.Outer
public import J2.Cover.Orbit
public import J2.Approx.Row

/-! # The parent column with two sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.SevenPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p q w J : K} {m : ℕ}

def pair (p w : K) (m : ℕ) : K[X] := C p*(X^m*(X-C w)^m)

theorem pair_ne (hp : p ≠ 0) : pair p w m ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hp)
    (mul_ne_zero (monic_X_pow _).ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)))

theorem pair_degree (hp : p ≠ 0) : (pair p w m).natDegree = m+m := by
  rw [pair,natDegree_C_mul hp,natDegree_mul (monic_X_pow _).ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,mul_one]

theorem pair_order (hp : p ≠ 0) (hw : w ≠ 0) : (pair p w m).rootMultiplicity w = m := by
  classical
  rw [pair,rootMultiplicity_mul (pair_ne hp),rootMultiplicity_C,zero_add,
    rootMultiplicity_mul (mul_ne_zero (monic_X_pow _).ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))),
    rootMultiplicity_eq_zero (by simp [IsRoot,hw]),zero_add,order_pow (X_sub_C_ne_zero _),
    rootMultiplicity_X_sub_C,ite_eq_left rfl,mul_one]

theorem pair_mixed (hp : p ≠ 0) (hw : w ≠ 0) (hm : 0 < m) (z : K) :
    (pair p w m).rootMultiplicity z ≠ (pair p w m).natDegree := by
  by_cases hz : z = w
  · rw [hz,pair_order hp hw,pair_degree hp]
    omega
  have ht := Cover.two_orders (pair_ne (m := m) (w := w) hp) hz
  rw [pair_order hp hw] at ht
  omega

structure Parent (P Q : Plane K) (p q w J : K) : Prop where
  pn : p ≠ 0
  qn : q ≠ 0
  wn : w ≠ 0
  upper : Upper 28 42 2 6 P Q (pair p w 14) (pair q w 21) J

theorem parent (hp : p ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) (hj : J ≠ 0)
    (he : border P = pair p w 14) (hf : border Q = pair q w 21)
    (hc : localJac 56 84 P Q = MvPolynomial.C J*x K^134) : Parent P Q p q w J := by
  refine ⟨hp,hq,hw,he,hf,pair_ne hp,pair_ne hq,by decide,by decide,pair_degree hp,
    pair_mixed hp hw (by decide),by decide,by decide,?_,hj,hc⟩
  intro u _ hu
  norm_num at hu
  omega

theorem Parent.chart (h : Parent P Q p q w J) :
    Chart (center w P) (center w Q) 2 3 28 6 7 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    row_center_starts (h.upper.first.trans_ne h.upper.fn) ?_,
    row_center_starts (h.upper.second.trans_ne h.upper.gn) ?_,J,h.upper.jn,?_⟩
  · rw [h.upper.first,pair_order h.pn h.wn]
  · rw [h.upper.second,pair_order h.qn h.wn]
  · rw [center,localJac_subst_y,h.upper.equation]
    simp [y]

end J2.TwoFiftyTwo.SevenPair
