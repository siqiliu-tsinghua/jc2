module

public import J2.TwoFiftyFive.Nine.Clear
public import J2.GD.Jet.Theta

/-! # Third-order vanishing at the origin from the original polynomial quotient -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

def disc (D : Polynomial K) :=
  1 + Polynomial.C (D.coeff 1)*Polynomial.X + Polynomial.C (D.coeff 0)*Polynomial.X^2

theorem disc_degree (D : Polynomial K) : (disc D).natDegree ≤ 2 := by
  unfold disc
  compute_degree!

theorem disc_delta (D : Polynomial K) : along (disc D) = delta D := by
  simp [disc,delta]

theorem lift_slice (D : Polynomial K) (P : Plane K) (j : ℕ) :
    slice (lift D P) (2*j) = disc D^j*slice P j := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) (i : ℕ) :
      slice (∑ t ∈ s, f t) i = ∑ t ∈ s, slice (f t) i := by
    simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [monomial_pair,lift,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_comm (y K^2),← disc_delta,mul_pow,← map_pow,← pow_mul,slice_scale,
    mul_left_comm (x K^_),slice_along_mul,slice_scale,slice_xy,slice_xy]
  by_cases he : d 1 = j
  · rw [he,ite_eq_left rfl,ite_eq_left rfl]; ring
  rw [ite_eq_right (by omega : 2*d 1 ≠ 2*j),ite_eq_right he]; ring

theorem pull_slice (P : Plane K) (j : ℕ) : (slice (pull P) j).natDegree ≤ j := by
  by_contra! h
  let i := (slice (pull P) j).natDegree
  have hn : entry (pull P) i j ≠ 0 := by
    rw [← slice_coeff]; exact Polynomial.leadingCoeff_ne_zero.mpr
      (fun he => by rw [he,Polynomial.natDegree_zero] at h; omega)
  apply hn
  rw [P.as_sum,map_sum,entry,coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  change entry _ i j = _
  rw [monomial_pair,pull,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,mul_assoc (x K^_),← pow_add,entry_scale,entry_xy]
  dsimp only [i]
  split <;> first | omega | simp

variable {W V : Plane K}

theorem low_at_origin (h : x K^10 ∣ y K*lift D W-delta D^2*pull V)
    (hi : 6 ≤ i) (hj : i ≤ 9) : Polynomial.X^3 ∣ coeffX W i := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj'
  obtain ⟨U,hu⟩ := h
  have hh := congrArg (fun P => slice P (2*j+1)) hu
  rw [slice_sub,slice_y_mul,lift_slice,← disc_delta,← map_pow,slice_along_mul,
    slice_x_pow_mul] at hh
  let Z := disc D^(2-j)*slice (pull V) (2*j+1)
  have hd : Z.natDegree ≤ 5 := by
    have he := Polynomial.natDegree_mul_le
      (p := disc D^(2-j)) (q := slice (pull V) (2*j+1))
    rw [Polynomial.natDegree_pow] at he
    have ht := Nat.mul_le_mul_left (2-j) (disc_degree D)
    have := pull_slice V (2*j+1)
    dsimp [Z]
    omega
  have he : Polynomial.X^10 ∣ slice W j-Z := by
    rw [← GD.xpow_cancel (f := disc D^j) (by simp [disc])]
    exact ⟨_,by rw [mul_sub,show Z = _ from rfl,← mul_assoc (disc D^j),← pow_add,
      Nat.add_sub_of_le (by omega : j ≤ 2)]; exact hh⟩
  have ht := Polynomial.X_pow_dvd_iff.mp he i (by omega)
  rw [Polynomial.coeff_sub,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Z.natDegree < i),
    sub_zero,slice_coeff] at ht
  exact (coeffX_coeff ..).trans ht

theorem OrbitData.cross_ne (h : OrbitData P Q f a J) (ht : ExchangeRows 2 P T a D) :
    border (cross 10 T) ≠ 0 := by
  have hh : (slice (cross 10 T) 24).eval 0 = 1 := ht.unit h.first h.monic h.degree
  rw [slice_border] at hh
  intro he
  rw [he,Polynomial.coeff_zero] at hh
  exact zero_ne_one hh

theorem OrbitData.at_zero [CharZero K] [IsAlgClosed K] (h : OrbitData P Q f a J)
    (ht : ExchangeRows 2 P T a D) (hu : ExchangeRows 3 Q U a D)
    (hw : x K^10 ∣ Nine.pole (a^2)^9*cross 15 U-cross 10 T*W)
    (hi : 6 ≤ i) (hj : i ≤ 9) : Polynomial.X^3 ∣ coeffX W i := by
  obtain ⟨Z,hz⟩ := h.old_clear (j := 3) (by decide) D
  apply low_at_origin (D := D) (V := Z) _ hi hj
  have ha : x K^10 ∣ y K*lift D (Nine.pole (a^2)^9*cross 15 U)-
      lift D (cross 10 T)*(delta D^2*pull Z) := from_old ht hu hz
  have hb : x K^10 ∣ y K*(lift D (Nine.pole (a^2)^9*cross 15 U)-lift D (cross 10 T)*lift D W) := by
    apply dvd_mul_of_dvd_right
    have he := map_dvd (lift D) hw
    rwa [map_pow (lift D),show lift D (x K) = x K from subst_x _ _,map_sub,
      map_mul (lift D) (cross 10 T)] at he
  apply x_pow_cancel (P := lift D (cross 10 T))
  · rw [border_lift]
    exact (Polynomial.expand_ne_zero (by decide : 0 < 2)).mpr (h.cross_ne ht)
  convert dvd_sub ha hb using 1
  ring

end J2.TwoFiftyFive.Nine
