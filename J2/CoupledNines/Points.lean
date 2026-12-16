module

public import J2.NineSides.Clock

/-! # Four root positions and the residual quadratic of the clock -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

structure Points (b p q : K) : Prop where
  base : b ≠ 0
  left : p ≠ 0
  right : q ≠ 0
  bp : b ≠ p
  bq : b ≠ q
  pq : p ≠ q

structure Orders (f : K[X]) (b p q : K) (m n : ℕ) : Prop extends Points b p q where
  zero : f.rootMultiplicity 0 = m
  other : f.rootMultiplicity b = m
  first : f.rootMultiplicity p = n
  second : f.rootMultiplicity q = n

theorem Points.dvd (h : Points b p q) (hf : f ≠ 0)
    (h₀ : m ≤ f.rootMultiplicity 0) (hb : m ≤ f.rootMultiplicity b)
    (hp : n ≤ f.rootMultiplicity p) (hq : n ≤ f.rootMultiplicity q) :
    (X*(X-C b))^m*((X-C p)*(X-C q))^n ∣ f := by
  have hz := coprime_linear (v := X-C q) (z := 0) (by simp [h.right])
  rw [map_zero,sub_zero] at hz
  have hw := coprime_linear (v := X-C q) (z := b) (by simp [sub_ne_zero.mpr h.bq])
  have ht := coprime_linear (v := X-C q) (z := p) (by simp [sub_ne_zero.mpr h.pq])
  rw [mul_pow,mul_pow,← mul_assoc]
  exact ((hz.pow.mul_left hw.pow).mul_left ht.pow).mul_dvd
    (three_dvd hf h.base h.left h.bp h₀ hb hp) ((le_rootMultiplicity_iff hf).mp hq)

theorem Orders.factor (h : Orders f b p q m n) (hf : f.Monic)
    (hd : f.natDegree = m+m+n+n) :
    f = (X*(X-C b))^m*((X-C p)*(X-C q))^n := by
  have h₁ := monic_X.mul (monic_X_sub_C b)
  have h₂ := (monic_X_sub_C p).mul (monic_X_sub_C q)
  refine eq_of_monic_of_dvd_of_natDegree_le ((h₁.pow _).mul (h₂.pow _)) hf
    (h.dvd hf.ne_zero h.zero.ge h.other.ge h.first.ge h.second.ge) ?_
  rw [(h₁.pow m).natDegree_mul (h₂.pow n),natDegree_pow,natDegree_pow,
    monic_X.natDegree_mul (monic_X_sub_C b),(monic_X_sub_C p).natDegree_mul (monic_X_sub_C q)]
  simp only [natDegree_X,natDegree_X_sub_C]
  omega

variable [CharZero K]

omit [CharZero K] in
theorem reduce (h : Clock 3 12 (F^9*G^3) (F*G*S) 1) :
    3*((5*derivative F*G-F*derivative G)*S-4*F*G*derivative S) = 1 := by
  apply mul_left_cancel₀ h.nz
  have hh := h.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at hh
  linear_combination hh

theorem Orders.clock (h : Orders f b p q 9 3) (hf : f.Monic) (hd : f.natDegree = 24)
    (hc : Clock 3 12 f g 1) :
    ∃ S : K[X], S.natDegree = 2 ∧
      Clock 3 12 ((X*(X-C b))^9*((X-C p)*(X-C q))^3)
        (X*(X-C b)*((X-C p)*(X-C q))*S) 1 := by
  have hv (w : K) (hw : 0 < f.rootMultiplicity w) : 1 ≤ g.rootMultiplicity w :=
    (rootMultiplicity_pos hc.nonzero).mpr (hc.at_root ((rootMultiplicity_pos hc.nz).mp hw)).1
  obtain ⟨S,he⟩ := h.dvd hc.nonzero (hv _ (by rw [h.zero]; decide))
    (hv _ (by rw [h.other]; decide)) (hv _ (by rw [h.first]; decide))
    (hv _ (by rw [h.second]; decide))
  rw [pow_one,pow_one] at he
  have hn := hc.nonzero
  rw [he] at hn
  have hd' : g.natDegree = 4+S.natDegree := by
    rw [he,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      (monic_X.mul (monic_X_sub_C b)).natDegree_mul ((monic_X_sub_C p).mul (monic_X_sub_C q)),
      monic_X.natDegree_mul (monic_X_sub_C b),(monic_X_sub_C p).natDegree_mul (monic_X_sub_C q)]
    simp
  have ht := hc.degree (by omega) (by omega)
  refine ⟨S,by omega,?_⟩
  rw [← h.factor hf hd,← he]
  exact hc

end J2.CoupledNines
