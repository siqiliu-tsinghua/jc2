module

public import J2.Univariate.Change
public import J2.Ratio

/-! # Integer invariants which scale with powers

Both weighted degrees and root orders on a projection scale with powers.
A single transfer argument will cover both kinds of divisibility.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w v : Weight} {a b A B : ℤ}

def Scales (μ : Plane K → ℤ) : Prop :=
  ∀ {P : Plane K}, P ≠ 0 → ∀ (n : ℕ) {c : K}, c ≠ 0 → μ (C c * P^n) = n*μ P

open Classical in
def weightMax (v : Weight) (P : Plane K) : ℤ :=
  if h : P ≠ 0 then (top_exists v h).choose else 0

theorem Top.weightMax (h : Top v P b) : J2.weightMax v P = b := by
  rw [J2.weightMax,dite_eq_left h.nonzero]
  exact (top_exists v h.nonzero).choose_spec.unique h

theorem scales_max (v : Weight) : Scales (weightMax v (K := K)) := by
  intro P hp n c hc
  obtain ⟨b,hb⟩ := top_exists v hp
  rw [((hb.pow n).C_mul hc).weightMax,hb.weightMax]

theorem scales_root (z : K) :
    Scales (fun P : Plane K => ((row P).rootMultiplicity z : ℤ)) := by
  intro P _ n c hc
  dsimp only
  rw [map_mul,map_pow,row_C]
  by_cases hr : row P = 0
  · rw [hr]
    cases n <;> simp
  · rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ hr)),
      Polynomial.rootMultiplicity_C,zero_add,order_pow hr,Nat.cast_mul]

theorem Scales.ratio [CharZero K] {μ : Plane K → ℤ} (hm : Scales μ)
    (hp : Top w P a) (hq : Top w Q b) (ha : 0 < a)
    (hj : jac (face w a P) (face w b Q) = 0) (he : A*b = B*a) :
    A*μ (face w b Q) = B*μ (face w a P) := by
  obtain ⟨r,s,c,hr,he',hc⟩ := commuting_relation hp hq ha hj
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at hc
    exact pow_ne_zero r hq.ne hc
  have hh := congrArg μ hc
  rw [hm hp.ne s hn] at hh
  have hh' : (r:ℤ)*μ (face w b Q) = (s:ℤ)*μ (face w a P) := by
    rw [← hh,← hm hq.ne r (one_ne_zero : (1:K) ≠ 0),map_one,one_mul]
  have hs : A*(s:ℤ) = B*r := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination (r:ℤ)*he - A*he'
  apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by omega)
  linear_combination A*hh' + μ (face w a P)*hs

theorem commuting_extrema [CharZero K] (hp : Top w P a) (hq : Top w Q b)
    (ha : 0 < a) (hj : jac (face w a P) (face w b Q) = 0) (he : A*b = B*a)
    {x y : ℤ} (hx : Top v (face w a P) x) (hy : Top v (face w b Q) y) :
    A*y = B*x := by
  have h := Scales.ratio (scales_max v) hp hq ha hj he
  rwa [hx.weightMax,hy.weightMax] at h

end J2
