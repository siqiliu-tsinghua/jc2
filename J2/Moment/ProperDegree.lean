module

public import J2.Moment.Proper
public import J2.Residue.Reverse

/-! # Degree of a proper numerator from an initial string of zero moments -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R Z : Plane K} {D W : K[X]}
    {i j k m n N γ l : ℕ}

structure Proper (D W : K[X]) (Z : Plane K) (i k : ℕ) : Prop where
  degree : W.natDegree ≤ k
  rem : D ∣ coeffX Z i - W

theorem Proper.unique {V : K[X]} (d : Proper D W Z i k) (e : Proper D V Z i k)
    (hd : D.natDegree = k+1) : W = V := by
  have h := dvd_sub e.rem d.rem
  rw [sub_sub_sub_cancel_left] at h
  by_contra hn
  have hu := natDegree_le_of_dvd h (sub_ne_zero.mpr hn)
  have := (natDegree_sub_le W V).trans (max_le d.degree e.degree)
  omega

theorem proper_exists (t : Table P Q R m n γ) (hm : 0 < m)
    (hh : MonicY (vertical D) (k+1)) (hq : Quiet P (vertical D*Q) m N)
    (hz : x K^N ∣ vertical D*Q-P*Z) (hi : i < N) :
    ∃ W, Proper D W Z i k ∧ W.coeff k = entry R i (m-1) := by
  obtain ⟨L,_,he⟩ := t.div
  obtain ⟨W,hd,hc,hw⟩ := proper t.monic hm hh hq hz t.low he hi
  refine ⟨W,⟨hd,?_⟩,hc⟩
  rw [hw,coeffX_sub,sub_sub_cancel,coeffX_vertical_mul]
  exact dvd_mul_right _ _

theorem Proper.moment (d : Proper D W Z i k) (t : Table P (y K^j*Q) R m n γ) (hm : 0 < m)
    (hd : D.natDegree = k+1) (hh : MonicY (vertical D) (k+1)) (hq : Quiet P (vertical D*Q) m N)
    (hz : x K^N ∣ vertical D*Q-P*Z) (hi : i < N) (hj : W.natDegree+j ≤ k) :
    W.coeff (k-j) = entry R i (m-1) := by
  have ha : Quiet P (vertical D*(y K^j*Q)) m N := by
    intro L T
    rw [mul_left_comm (vertical D),← mul_assoc L]
    exact hq _ T
  have hb : x K^N ∣ vertical D*(y K^j*Q)-P*(y K^j*Z) := by
    rw [mul_left_comm (vertical D),mul_left_comm P,← mul_sub]
    exact dvd_mul_of_dvd_right hz _
  obtain ⟨U,hu,he⟩ := proper_exists t hm hh ha hb hi
  have hw : Proper D (X^j*W) (y K^j*Z) i k := by
    constructor
    · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    rw [← vertical_X,← map_pow,coeffX_vertical_mul,← mul_sub]
    exact dvd_mul_of_dvd_right d.rem _
  rw [← hw.unique hu hd,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  exact he

/-- Vanishing of consecutive polynomial moments reduces the degree of the
proper numerator by the same amount. -/
theorem Proper.bound (d : Proper D W Z i k) (hl : l ≤ k)
    (hm : ∀ j < l, W.natDegree+j ≤ k → W.coeff (k-j) = 0) :
    W.natDegree + l ≤ k := by
  by_contra! he
  have hw : W ≠ 0 := by intro h; simp [h] at he; omega
  have := d.degree
  have hc := hm (k-W.natDegree) (by omega) (by omega)
  rw [Nat.sub_sub_self this,coeff_natDegree] at hc
  exact (leadingCoeff_ne_zero.mpr hw) hc

end J2.Moment
