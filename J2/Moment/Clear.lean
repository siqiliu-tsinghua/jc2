module

public import J2.Coefficients.Horizontal
public import J2.Residue.Weight

/-! # Clearing the finite poles of a rational moment

The coefficient of Y⁻¹ of every polynomial multiple detects the whole
remainder, even over the nonreduced ring K[X]/(X^N).
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment

variable {K : Type*} [Field K] {P Q L R T : Plane K} {m N j : ℕ} {d : ℤ}

def Quiet (P Q : Plane K) (m N : ℕ) : Prop :=
  ∀ L T : Plane K, Low (L*Q-P*T) m → ∀ i < N, entry (L*Q-P*T) i (m-1) = 0

theorem Quiet.last (h : Quiet P Q m N) (hr : Low R m) (he : R = L*Q-P*T) :
    Polynomial.X^N ∣ slice R (m-1) := by
  subst R
  exact Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [slice_coeff,h L T hr i hi]

theorem Quiet.all (h : Quiet P Q m N) (hp : MonicY P m)
    (hr : Low R m) (he : R = L*Q-P*T) (hj : j < m) :
    Polynomial.X^N ∣ slice R j := by
  induction ha : m-1-j using Nat.strong_induction_on generalizing R L T j with
  | h a ih =>
    have hd := h.last hr he
    by_cases ht : j = m-1
    · rwa [ht]
    have hy : Bound (axis 1) (y K*R) m :=
      ((bound_y _ _).mul hr).mono (by simp [axis])
    have hz := hp.cancel hy le_rfl
    rw [Int.toNat_natCast,show m = m-1+1 by omega] at hz
    rw [slice_y_mul,Nat.sub_add_cancel (by omega : 1 ≤ m),sub_self,Int.toNat_zero,pow_zero,mul_one] at hz
    have hh := ih _ (by omega : m-1-(j+1) < a) hz
      (show y K*R-P*along (slice R (m-1)) = (y K*L)*Q-P*(y K*T+along (slice R (m-1)))
        by rw [he]; ring) (by omega) rfl
    rw [slice_sub,slice_y_mul,mul_comm P,slice_along_mul] at hh
    exact (dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp hh

theorem Quiet.clear (h : Quiet P Q m N) (hp : MonicY P m) (hm : 0 < m)
    (hq : Bound (axis 1) Q d) :
    ∃ Z : Plane K, Bound (axis 1) Z (d-m) ∧ Bound (axis 0) Z ((N:ℤ)-1) ∧
      x K^N ∣ Q-P*Z := by
  obtain ⟨T,ht,hr⟩ := hp.divide hm hq
  have hd : x K^N ∣ Q-P*T := by
    apply x_pow_dvd
    intro t hmem
    by_contra! hl
    have hh := hr _ hmem
    rw [wt_axis] at hh
    have hu := h.all hp hr (L := 1) (by rw [one_mul]) (by omega : t 1 < m)
    have hv := Polynomial.X_pow_dvd_iff.mp hu (t 0) hl
    rw [slice_coeff,entry,idx_eta] at hv
    exact mem_support_iff.mp hmem hv
  obtain ⟨Z,W,he,hz⟩ := cut_x T N
  refine ⟨Z,?_,hz,?_⟩
  · intro t hmem
    have hi := hz _ hmem
    rw [wt_axis] at hi
    apply ht
    have hh : entry T (t 0) (t 1) = entry Z (t 0) (t 1) := by
      rw [he,entry_add,entry_x_pow_mul (by omega : t 0 < N),add_zero]
    rw [entry,entry,idx_eta] at hh
    exact mem_support_iff.mpr (hh.trans_ne (mem_support_iff.mp hmem))
  · obtain ⟨U,hU⟩ := hd
    exact ⟨U+P*W,by rw [he] at hU; linear_combination hU⟩

end J2.Moment
