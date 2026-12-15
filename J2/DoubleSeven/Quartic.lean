module

public import J2.DoubleSeven.Reciprocal

/-! # Reconstructing a common quartic center from a constant determinant -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ} {A L N T₀ : K[X]}
open TwoTwentyEight Moment

omit [CharZero K] in
theorem quartic (hn : N ≠ 0) (hd : N.natDegree ≤ 1) (ht : T₀.natDegree ≤ 9)
    (he : N*T₀-L*L = C b) :
    ∃ A : K[X], ∃ z : K, A.natDegree ≤ 4 ∧ L = A*N+C z ∧ T₀ = A^2*N+2*C z*A := by
  have hr : ∃ z : K, z^2 = -b ∧ N ∣ L-C z := by
    by_cases hh : N.natDegree = 0
    · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (by decide : 0 < 2)
      have hu : IsUnit N := by
        rw [eq_C_of_natDegree_eq_zero hh,isUnit_C,isUnit_iff_ne_zero]
        exact fun he => hn (by rw [eq_C_of_natDegree_eq_zero hh,he,map_zero])
      exact ⟨_,hz,hu.dvd⟩
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root N (by
      rw [degree_eq_natDegree hn]; simp [hh])
    refine ⟨L.eval t,?_,?_⟩
    · have e := congrArg (eval t) he
      rw [eval_sub,eval_mul,eval_mul,eval_C,ht.eq_zero] at e
      linear_combination -e
    have hv := dvd_iff_isRoot.mpr ht
    obtain ⟨g,hg⟩ := hv
    have hg' : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hn)
    rw [hg,natDegree_mul (X_sub_C_ne_zero _) hg',natDegree_X_sub_C] at hd
    have hu : IsUnit g := by
      have h0 : g.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0,isUnit_C,isUnit_iff_ne_zero]
      exact fun he => hg' (by rw [eq_C_of_natDegree_eq_zero h0,he,map_zero])
    rw [hg]
    obtain ⟨v,hv⟩ := (hu.dvd : g ∣ 1)
    obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (show (L-C (L.eval t)).IsRoot t by simp [IsRoot])
    exact ⟨w*v,by rw [hw,mul_mul_mul_comm,← hv,mul_one]⟩
  obtain ⟨z,hz,A,ha⟩ := hr
  have hv : L = A*N+C z := by linear_combination ha
  have he' : T₀ = A^2*N+2*C z*A := by
    apply mul_right_cancel₀ hn
    have hh := congrArg C hz
    rw [map_pow,map_neg] at hh
    rw [hv] at he
    linear_combination he+hh
  refine ⟨A,z,?_,hv,he'⟩
  by_contra! hh
  have hu : (2*C z*A).natDegree < (A^2*N).natDegree := by
    rw [natDegree_mul (pow_ne_zero _
      (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))) hn,natDegree_pow]
    have h₂ : (2*C z).natDegree ≤ 0 := by compute_degree
    exact natDegree_mul_le.trans_lt (by omega)
  rw [he',natDegree_add_eq_left_of_natDegree_lt hu,natDegree_mul (pow_ne_zero _
    (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))) hn,natDegree_pow] at ht
  omega

/-- Three successive coefficients of the cleared quotient about a
common center of degree at most four. -/
structure Centre (Z : Plane K) (N A : K[X]) (z : K) : Prop where
  base : N.natDegree ≤ 1
  left : N.eval 0 ≠ 0
  right : N.eval 1 ≠ 0
  degree : A.natDegree ≤ 4
  fifth : coeffX Z 5 = span K^4*N
  sixth : coeffX Z 6 = span K^2*(A*N+C z)
  seventh : coeffX Z 7 = A^2*N+2*C z*A

theorem Clearing.centre_of (t : Clearing P Q Z) (h : PairFace P Q f J)
    (hp : Box P 8 40) (hq : Box Q 12 60) :
    ∃ N A z, Centre Z N A z := by
  obtain ⟨ha,_,hc,hd⟩ := t.bounds_of h.equation (by
    rw [slice_border,h.first,← show (f^2).natDegree = 40 by rw [natDegree_pow,h.degree],
      coeff_natDegree,(h.monic.pow 2).leadingCoeff]) hp hq
  obtain ⟨N,hN⟩ := ends_dvd (k := 14) (fun _ _ e => t.low_of h e) (i := 5) (l := 4) (by decide)
  obtain ⟨L,hL⟩ := ends_dvd (k := 14) (fun _ _ e => t.low_of h e) (i := 6) (l := 2) (by decide)
  have hne (t₀ : K) {w : K} (e : EndPoint t₀ w) : N.eval t₀ ≠ 0 :=
    fun he => (t.units_of h e).2 (by rw [e.value hN,he,mul_zero])
  have hn := hne 0 (w := -1) (.inl ⟨rfl,rfl⟩)
  have hn' : N ≠ 0 := by intro e; exact hn (by simp [e])
  rw [hN,natDegree_mul (span_monic.pow 4).ne_zero hn',natDegree_pow,span_degree] at ha
  rw [hN,hL,show span K^4*N*coeffX Z 7-span K^2*L*(span K^2*L) =
    span K^4*(N*coeffX Z 7-L*L) by ring] at hd
  have hu : (N*coeffX Z 7-L*L).natDegree = 0 := by
    by_cases he : N*coeffX Z 7-L*L = 0
    · simp [he]
    rw [natDegree_mul (span_monic.pow 4).ne_zero he,natDegree_pow,span_degree] at hd
    omega
  obtain ⟨A,z,hA,e,h₇⟩ := quartic hn' (by omega) hc (eq_C_of_natDegree_eq_zero hu)
  exact ⟨N,A,z,by omega,hn,hne 1 (w := 1) (.inr ⟨rfl,rfl⟩),hA,hN,by rw [hL,e],h₇⟩

theorem Clearing.centre (t : Clearing P Q Z) (h : Twin P Q R f J)
    (hp : Bound (axis 0) P 8) (hq : Bound (axis 0) Q 12) :
    ∃ N A z, Centre Z N A z :=
  t.centre_of h.pairFace ⟨hp,h.table.monic.bound⟩ ⟨hq,h.table.second.axis_of_level (by decide)⟩

end J2.DoubleSeven
