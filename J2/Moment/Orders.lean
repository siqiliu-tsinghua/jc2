module

public import J2.Moment.Shear

/-! # Orders of the two rows after the common translation -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {m k d r i E F : ℕ} {c : ℤ}
    {a b : Polynomial K}

theorem Mark.divides (h : Mark P Q m a) (hm : 0 < m)
    (hp : border P = Polynomial.X^m) (hk : 0 < k)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m)))
    (hq : Bound (inward k 1) Q (-(r:ℤ))) (hd : d+k*(m-1) ≤ r) :
    Polynomial.X^d ∣ a := by
  let N := k*m+r+1
  obtain ⟨B,R,hR,hB,hcR⟩ := (h.poly hp).jet hm (N := N) (by unfold N; omega)
  have h' := hR.zoom hm (hB.trans hp) hk (by decide : 0 < 1) hw
    (show k*m+r ≤ 1*N by unfold N; omega)
  have hQ : x K^r ∣ zoom k 1 Q := ⟨_,zoom_eq hq⟩
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  have hh : 1*j+k*(m-1) < r := by omega
  have hv := h'.cancel hh ((pow_dvd_pow _ hh).trans hQ)
  rw [entry_zoom _ (by decide),hcR j (by unfold N; omega)] at hv
  exact hv

theorem Mark.rows (h : Mark P Q m a) (h' : Mark P (y K*Q) m b) (hm : 0 < m)
    (hp : border P = Polynomial.X^m) (hk : 0 < k)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m)))
    (hq : Bound (inward k 1) Q (-(r:ℤ))) (hd : d+k*(m-1) ≤ r) :
    Polynomial.X^d ∣ a ∧ Polynomial.X^(d+k) ∣ b := by
  refine ⟨h.divides hm hp hk hw hq hd,h'.divides hm hp hk hw (r := r+k) ?_ (by omega)⟩
  exact ((bound_y _ _).mul hq).mono (by rw [inward_one,Nat.cast_add]; omega)

theorem order_bound (h : x K^r ∣ zoom k 1 Q) : Bound (inward k 1) Q (-(r:ℤ)) := by
  intro d hd
  rw [wt_inward,neg_le_neg_iff,one_mul,← Nat.cast_mul,← Nat.cast_add,Nat.cast_le]
  by_contra! hn
  have hh := x_dvd_entry h (by omega : 1*d 0+k*d 1 < r) (d 1)
  rw [entry_zoom _ (by decide),entry,idx_eta] at hh
  exact mem_support_iff.mp hd hh

/-- At the last integral slope, any residue presentation of the denominator
controls the companion in its source equation. -/
theorem Mark.companion [CharZero K] (h : Mark P Z m a) (hm : 0 < m)
    (hp : border P = Polynomial.X^m) (hj : Order P Q E F c) (hc : c ≤ E)
    (h₀ : c ≤ k) (hk : 0 < k) (he : k*m = E)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m))) : Bound (inward k 1) Q (-(F:ℤ)) := by
  obtain ⟨B,R,hR,hB,_⟩ := (h.poly hp).jet hm (N := k*m+1) (by omega)
  have h' := hR.zoom hm (hB.trans hp) hk (by decide : 0 < 1) hw
    (show k*m+1 ≤ 1*(k*m+1) by omega)
  have hh := hj.change hc (show k*m ≤ 1*E by omega) hw
  rw [one_mul,he,tsub_self,one_mul,Nat.cast_one,one_mul] at hh
  apply order_bound
  exact hh.regular (by omega) (h'.degree hm (by decide))

variable [CharZero K] [IsAlgClosed K]

theorem Mark.zero (h : Mark P Q m a) (hm : 0 < m) (hp : border P = Polynomial.X^m)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (hh : ((E:ℤ)+i-F)*m < E) : a.coeff i = 0 := by
  obtain ⟨B,R,hR,hB,hcR⟩ := (h.poly hp).jet hm (N := i+2*E+1) (by omega)
  by_contra hn
  exact not_le_of_gt hh (weight hR hm (hB.trans hp) (i := i) (by omega)
    ((hcR i (by omega)).trans_ne hn) hj hc)

omit [CharZero K] [IsAlgClosed K] in
theorem row_coeff {G : Polynomial K} (ha : Polynomial.X^d ∣ a)
    (ht : ∀ j, d < j → a.coeff j = 0) (hb : Polynomial.X^(d+k) ∣ b+G*a)
    (hi : i < k) : b.coeff (i+d)+G.coeff i*a.coeff d = 0 := by
  have he : a = Polynomial.C (a.coeff d)*Polynomial.X^d := by
    ext j
    rw [Polynomial.coeff_C_mul_X_pow]
    split
    · congr 1
    rcases lt_or_gt_of_ne (show j ≠ d by omega) with h|h
    · exact Polynomial.X_pow_dvd_iff.mp ha j h
    exact ht j h
  have hh := Polynomial.X_pow_dvd_iff.mp hb (i+d) (by omega)
  rw [Polynomial.coeff_add,he,← mul_assoc,Polynomial.coeff_mul_X_pow,Polynomial.coeff_mul_C] at hh
  exact hh

omit [CharZero K] [IsAlgClosed K] in
theorem turn_gap {M u v : ℕ} {r : ℤ} (hp : Box P m M)
    (hw : Bound (inward 2 5) P (-r)) (hi : 5*((m:ℤ)-v)+2*((M:ℤ)-u) < r) :
    (slice (turn m M P) v).coeff u = 0 := by
  rw [slice_coeff]
  by_contra hn
  obtain ⟨t,ht,he⟩ := turn_hit (mem_support_iff.mpr hn)
  have hh := hw _ ht
  have hx := hp.left _ ht
  have hy := hp.right _ ht
  rw [idx_eq_iff] at he
  rw [wt_inward] at hh
  rw [wt_axis] at hx hy
  omega

end J2.Moment
