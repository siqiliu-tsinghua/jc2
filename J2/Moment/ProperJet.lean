module

public import J2.Moment.ProperDegree
public import J2.Moment.ModelCharts

/-! # Reading proper numerators in a nonmonic column -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue

variable {K : Type*} [Field K] {P Q B U V Z : Plane K} {D W : K[X]}
    {i j k m N t : ℕ} {v : K}

theorem Prepared.proper (h : Prepared P B U V m t) (hm : 0 < m)
    (hh : MonicY (vertical D) (k+1)) (hq : Quiet B (U*(vertical D*Q)) m N)
    (hz : x K^N ∣ vertical D*Q-P*Z) (hv : AtIndex P Q m t i v) (hi : i < N) (ht : N ≤ t) :
    ∃ W, Proper D W Z i k ∧ W.coeff k = v := by
  obtain ⟨W,L,hd,hc,hw⟩ := h.proper_at hm hh hq hz hv hi ht
  refine ⟨W,⟨hd,?_⟩,hc⟩
  rw [hw,coeffX_sub,sub_sub_cancel,coeffX_vertical_mul]
  exact dvd_mul_right _ _

/-- The next unobserved coefficient of the proper numerator can be
read with any finite division piece of sufficient precision. -/
theorem Proper.read (d : Proper D W Z i k) (h : Prepared P B U V m t) (hm : 0 < m)
    (hd : D.natDegree = k+1) (hh : MonicY (vertical D) (k+1))
    (hq : Quiet B (U*(vertical D*Q)) m N) (hz : x K^N ∣ vertical D*Q-P*Z)
    (hi : i < N) (ht : N ≤ t) (hj : W.natDegree+j ≤ k)
    (hv : AtIndex P (y K^j*Q) m t i v) : W.coeff (k-j) = v := by
  have ha : Quiet B (U*(vertical D*(y K^j*Q))) m N := by
    intro L T
    rw [mul_left_comm (vertical D),mul_left_comm U,← mul_assoc L]
    exact hq _ T
  have hb : x K^N ∣ vertical D*(y K^j*Q)-P*(y K^j*Z) := by
    rw [mul_left_comm (vertical D),mul_left_comm P,← mul_sub]
    exact dvd_mul_of_dvd_right hz _
  obtain ⟨A,hu,he⟩ := h.proper hm hh ha hb hv hi ht
  have hw : Proper D (X^j*W) (y K^j*Z) i k := by
    constructor
    · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    rw [← vertical_X,← map_pow,coeffX_vertical_mul,← mul_sub]
    exact dvd_mul_of_dvd_right d.rem _
  rw [← hw.unique hu hd,coeff_X_pow_mul',ite_eq_left (by omega)] at he
  exact he

end J2.Moment
