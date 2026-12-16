module

public import J2.CoupledNines.Points
public import J2.PureSevens.Ratio

/-! # Positions, leading coefficients and the sole extra clock root -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V T W H : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t e J : K} {i j k m n : ℕ}

structure Base (f : K[X]) (a b d : K) : Prop extends CoupledNines.Points d a b where
  zero : f.rootMultiplicity 0 = 3
  other : f.rootMultiplicity d = 1
  first : f.rootMultiplicity a = 7
  second : f.rootMultiplicity b = 7

theorem Base.factor (h : Base f a b d) (hf : f.Monic) (hd : f.natDegree = 18) :
    f = X^3*(X-C d)*((X-C a)*(X-C b))^7 := by
  have hu := (monic_X_pow 3).mul (monic_X_sub_C d)
  have hv := (monic_X_sub_C a).mul (monic_X_sub_C b)
  refine eq_of_monic_of_dvd_of_natDegree_le (hu.mul (hv.pow 7)) hf ?_ ?_
  · have hz := coprime_linear (v := X-C b) (z := 0) (by simp [h.right])
    rw [map_zero,sub_zero] at hz
    have hw := coprime_linear (v := X-C b) (z := d) (by simp [sub_ne_zero.mpr h.bq])
    have ht := coprime_linear (v := X-C b) (z := a) (by simp [sub_ne_zero.mpr h.pq])
    rw [mul_pow,← mul_assoc]
    apply ((hz.pow_left.mul_left hw).pow_right.mul_left ht.pow).mul_dvd
    · simpa only [pow_one] using three_dvd hf.ne_zero h.base h.left h.bp
        h.zero.ge h.other.ge h.first.ge
    exact (le_rootMultiplicity_iff hf.ne_zero).mp h.second.ge
  rw [hu.natDegree_mul (hv.pow 7),natDegree_pow,(monic_X_pow 3).natDegree_mul (monic_X_sub_C d),
    (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b),hd]
  simp

theorem Base.amplitudes (h : Base f a b d) (hf : f.Monic) (hd : f.natDegree = 18) :
    amplitude f 7 a = (a-b)^7*a^3*(a-d) ∧
    -amplitude f 7 b = (a-b)^7*b^3*(b-d) := by
  have hh := h.factor hf hd
  rw [mul_pow] at hh
  have ha : f = (X-C a)^7*((X-C b)^7*X^3*(X-C d)) := by rw [hh]; ring
  have hb : f = (X-C b)^7*((X-C a)^7*X^3*(X-C d)) := by rw [hh]; ring
  rw [amplitude_factor ha,amplitude_factor hb]
  simp
  ring

variable [CharZero K]

theorem Base.clock (h : Base f a b d) (hc : Clock 5 18 f g 1) (hd : f.natDegree = 18) :
    ∃ e s : K, s ≠ 0 ∧
      g = X*(X-C d)*((X-C a)*(X-C b))*(C s*(X-C e)) := by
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
      (monic_X.mul (monic_X_sub_C d)).natDegree_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)),
      monic_X.natDegree_mul (monic_X_sub_C d),(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
    simp
  have ht := hc.degree (by omega) (by omega)
  have hs : S.natDegree = 1 := by omega
  have hu : S.coeff 1 ≠ 0 := by
    rw [← hs,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hn)
  refine ⟨-(S.coeff 0/S.coeff 1),S.coeff 1,hu,?_⟩
  rw [he]
  congr 1
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hs.le]
  rw [map_neg,sub_neg_eq_add,mul_add,← map_mul,mul_div_cancel₀ _ hu]

end J2.PureSevens
