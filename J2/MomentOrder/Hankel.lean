module

public import J2.Moment.Four
public import J2.MomentOrder.Ceiling

/-! # Reflected polynomial moments at equality in the reverse order estimate -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S T : Plane K} {a b c G : K[X]}
    {m n E F d l j k i N γ : ℕ} {J : K}

def back (R : Plane K) (γ m n : ℕ) := slice (invert γ n R) (m-1)

theorem reverse_mark (t : Table P Q R m n γ) :
    Mark (invert γ m P) (invert γ n Q) m (back R γ m n) := by
  obtain ⟨L,hl,he⟩ := t.div
  have hm := t.monic.invert t.first
  refine ⟨hm.bound,reindex (dir 1 γ) ((n-(m:ℤ))*γ) 1 L,?_,?_⟩
  all_goals
    unfold invert
    rw [← t.first.reindex_mul hl,
      show (m:ℤ)*γ+(n-(m:ℤ))*γ = n*(γ:ℤ) by ring,← map_sub,he,add_sub_cancel_left]
  · exact reindex_y _ t.low
  rw [hm.top,one_mul]
  rfl

theorem back_coeff (t : Table P Q R m n γ)
    (he : i+j+(m-1)*γ = n*γ) : (back R γ m n).coeff j = entry R i (m-1) :=
  (slice_coeff _ _ _).trans (t.reverse_entry he)

theorem back_bound (t : Table P Q R m n γ) (hk : k+l+(m-1)*γ = n*γ)
    (hw : ∀ i < k, entry R i (m-1) = 0) : (back R γ m n).natDegree ≤ l := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  rw [back,slice_coeff] at hn
  have hu := t.numerator.invert_level _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_one,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul] at hu
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (Nat.cast_le.mp hu)
  rw [t.reverse_entry (i := j) (by rw [hj,add_assoc]),hw _ (by omega)] at hn
  exact hn rfl

theorem reverse_four (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (g : Table P (y K*Q) S m (1+n) γ) (u : Table P (y K^2*Q) T m (2+n) γ) :
    ∃ f, Four (invert γ m P) (invert γ n Q) m (back R γ m n)
      (back S γ m (1+n)) (back T γ m (2+n)) f := by
  obtain ⟨W,w⟩ := moment_table t hm hγ 3
  have hg := reverse_mark g
  have hu := reverse_mark u
  have hw := reverse_mark w
  rw [← pow_one (y K),t.invert_moment,pow_one] at hg
  rw [t.invert_moment,pow_two,mul_assoc] at hu
  rw [t.invert_moment,pow_succ,pow_two,mul_assoc,mul_assoc] at hw
  exact ⟨_,reverse_mark t,hg,hu,hw⟩

/-- At an extremal ordinary residue the invariant two-by-two minor
turns a degree bound for the linear moment into a longer initial gap
for the quadratic moment. -/
theorem back_hankel [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hγ : 0 < γ) (g : Table P (y K*Q) S m (1+n) γ) (u : Table P (y K^2*Q) T m (2+n) γ)
    {z : ℤ} (hj : Source (invert γ m P) (invert γ n Q) E F z)
    (hz : z*m ≤ E) (hd : 0 < d) (he : d*m = E) (hi : ((E:ℤ)+i-F)*m = E)
    (ha : (back R γ m n).natDegree ≤ i) (hn : (back R γ m n).coeff i ≠ 0)
    (hb : (back S γ m (1+n)).natDegree ≤ k)
    (hl : k+k < i+j) (hj' : i+j < 2*(i+d)) :
    (back T γ m (2+n)).coeff j = 0 := by
  obtain ⟨f,hf⟩ := reverse_four t hm hγ g u
  have ht : (slice (invert γ m P) m).eval 0 = 1 := by
    rw [invert,(t.monic.invert t.first).top,eval_one]
  have hw : Moment.Power (invert γ m P) (invert γ n Q) E F z := by
    obtain ⟨J,hJ⟩ := hj
    exact ⟨invert γ n Q,F,1,by simp,by simp,by rw [Moment.Order,hJ]; exact dvd_mul_left _ _⟩
  obtain ⟨h₀,h₁,_⟩ := hf.orders hm ht hw hz hn hi hd he
  have h := X_pow_dvd_iff.mp h₁ (i+j) hj'
  rw [Moment.hankel,coeff_sub,coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt ((Nat.add_le_add hb hb).trans_lt hl)),sub_zero] at h
  have he' : back R γ m n = C ((back R γ m n).coeff i)*X^i := by
    ext r
    rw [coeff_C_mul,coeff_X_pow]
    rcases lt_trichotomy r i with hr|rfl|hr
    · rw [ite_eq_right (by omega),mul_zero]; exact X_pow_dvd_iff.mp h₀ r hr
    · simp
    rw [ite_eq_right (by omega),mul_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [he',mul_assoc,coeff_C_mul,add_comm i j,coeff_X_pow_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn

end J2.MomentOrder
