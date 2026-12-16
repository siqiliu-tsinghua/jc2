module

public import J2.Local.Rim
public import J2.Coefficients.Division
public import J2.Residue.Regular

/-! # Leading coefficients in two simultaneous horizontal bounds -/

@[expose] public section
noncomputable section
namespace J2.Rim
open Polynomial

variable {K : Type*} [Field K] {P Q R S : Plane K}
    {d a b c : K} {m n i j k l : ℕ} {f g : K[X]}

/-- Both horizontal bounds act on the highest vertical coefficient.
This estimate includes the case of coinciding directions. -/
theorem leading (hp : Rim m P d) (hb : Bound (axis 1) P j)
    (hi : entry P i j ≠ 0) : 2*i+j ≤ 2*m := by
  have hw := hp.width _ (MvPolynomial.mem_support_iff.mpr hi)
  rw [wt_axis,idx_left] at hw
  by_cases he : i+j ≤ m
  · omega
  let l := i+j-m
  let H := diagonalRow m l P
  have hz : H ≠ 0 := by
    have hh : H.coeff (m-i) = entry P i j := by
      unfold H
      rw [diagonal_coeff,ite_eq_left (by omega),show m-(m-i) = i by omega,
        show m-i+l = j by unfold l; omega]
    exact fun h => hi (by rw [← hh,h,coeff_zero])
  have hd : H.natDegree ≤ m-i := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [show H = diagonalRow m l P from rfl,diagonal_coeff]
    split
    · by_contra hn
      have := hb _ (MvPolynomial.mem_support_iff.mpr hn)
      rw [wt_axis,idx_right] at this
      unfold l at this
      omega
    rfl
  have hn : H.comp (X+C d) ≠ 0 := by
    intro h
    have hh := congrArg (fun A : K[X] => A.comp (X-C d)) h
    simp [comp_assoc] at hh
    exact hz hh
  have hl := natDegree_le_of_dvd (hp.translated l) hn
  rw [natDegree_X_pow,natDegree_comp,natDegree_X_add_C,mul_one] at hl
  unfold H at hd
  unfold l at hl hd
  omega

theorem leading_slice (hp : Rim m P d) (hb : Bound (axis 1) P j)
    (hs : slice P j ≠ 0) : 2*(slice P j).natDegree+j ≤ 2*m :=
  hp.leading hb (by rw [← slice_coeff,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hs)

theorem slice_le (hp : Rim m P d) (hb : Bound (axis 1) P j)
    (he : 2*m < 2*(i+1)+j) : (slice P j).natDegree ≤ i := by
  by_cases hs : slice P j = 0
  · simp [hs]
  have := hp.leading_slice hb hs
  omega

theorem weaken (hp : Rim m P d) (h : m ≤ n) : Rim n P d :=
  ⟨hp.width.mono (by omega),hp.other.mono (by omega),fun hd => (hp.same hd).mono (by omega)⟩

theorem add (hp : Rim m P d) (hq : Rim m Q d) : Rim m (P+Q) d :=
  ⟨hp.width.add hq.width,by rw [map_add];exact hp.other.add hq.other,
    fun hd => (hp.same hd).add (hq.same hd)⟩

theorem sub (hp : Rim m P d) (hq : Rim m Q d) : Rim m (P-Q) d :=
  ⟨hp.width.sub hq.width,by rw [map_sub];exact hp.other.sub hq.other,
    fun hd => (hp.same hd).sub (hq.same hd)⟩

theorem mul (hp : Rim m P d) (hq : Rim n Q d) : Rim (m+n) (P*Q) d :=
  ⟨by rw [Nat.cast_add];exact hp.width.mul hq.width,
    by rw [map_mul,Nat.cast_add];exact hp.other.mul hq.other,
    fun hd => ((hp.same hd).mul (hq.same hd)).mono (by omega)⟩

theorem zero (m : ℕ) (d : K) : Rim m 0 d :=
  ⟨bound_zero _ _,by rw [map_zero];exact bound_zero _ _,fun _ => bound_zero _ _⟩

theorem horizontal (h : f.natDegree ≤ m) (d : K) : Rim m (along f) d := by
  have hh : Bound (axis 0) (along f) m := by
    intro u hu
    have := along_degree h 0 u hu
    rw [wt_axis]
    simpa [wt_dir] using this
  refine ⟨hh,by rw [tilt,subst_along];exact hh,?_⟩
  intro _ u hu
  have h₁ := hh u hu
  have h₂ := along_bound f u hu
  rw [wt_axis] at h₁ h₂
  rw [wt_dir]
  omega

end J2.Rim
