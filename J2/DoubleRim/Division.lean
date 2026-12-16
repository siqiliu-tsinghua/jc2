module

public import J2.DoubleRim.Leading
public import J2.Residue.DoubleMoment

/-! # Euclidean division preserving the two horizontal bounds -/

@[expose] public section
noncomputable section
namespace J2.Rim
open Polynomial

variable {K : Type*} [Field K] {P Q R S : Plane K}
    {d a b c : K} {m n i j k l : ℕ} {f g : K[X]}
open Residue

theorem linear (d : K) : MonicY (y K) 1 ∧ Rim 1 (y K) d := by
  refine ⟨⟨by simpa using bound_y_pow K 1,by simpa using slice_y_pow (K := K) 1 1⟩,
    (bound_y _ _).mono (by decide),?_,fun _ => (bound_y _ _).mono (by decide)⟩
  rw [tilt,subst_y,shiftY,pow_one]
  exact ((bound_y _ _).mono (by decide)).add ((bound_x _ _).C_mul d)

theorem quadratic (d : K) : MonicY (quadWeight d) 2 ∧ Rim 1 (quadWeight d) d := by
  have hy : Bound (axis 0) (y K) 0 := bound_y _ _
  have hx : Bound (axis 0) (x K) 1 := bound_x _ _
  have hz : Bound (axis 1) (MvPolynomial.C d*x K) 0 := (bound_x _ _).C_mul d
  have hv := (linear d).1
  refine ⟨hv.mul (show MonicY (y K-MvPolynomial.C d*x K) 1 from
    ⟨hv.bound.sub (hz.mono (by decide)),by rw [slice_sub,hv.top,hz.slice_zero (by decide),sub_zero]⟩),
    hy.mul ((hy.mono (by decide)).sub (hx.C_mul d)),?_,?_⟩
  · rw [quadWeight,tilt,map_mul,map_sub,map_mul,subst_x,subst_C,subst_y,shiftY,pow_one,
      add_sub_cancel_right]
    exact ((hy.mono (by decide : (0:ℤ) ≤ 1)).add (hx.C_mul d)).mul hy
  rintro rfl
  rw [quadWeight,map_zero,zero_mul,sub_zero]
  exact (bound_y _ _).mul (bound_y _ _)

theorem basis (n : ℕ) (d : K) : ∃ W : Plane K, MonicY W n ∧ Rim ((n+1)/2) W d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have ht := horizontal (show (1:K[X]).natDegree ≤ 0 by simp) d
      rw [map_one] at ht
      exact ⟨_,(linear d).1.pow 0,by simpa using ht⟩
    | 1 => exact ⟨_,linear d⟩
    | n+2 =>
      obtain ⟨W,h,h'⟩ := ih n (by omega)
      exact ⟨_,h.mul (quadratic d).1,(h'.mul (quadratic d).2).weaken (by omega)⟩

theorem step (hs : MonicY S (2*n)) (hu : Rim n S d) (hp : Rim m P d)
    (hb : Bound (axis 1) P j) (hj : 2*n ≤ j) (hn : n ≤ m) :
    ∃ W, Rim (m-n) W d ∧ Rim m (P-S*W) d ∧ Bound (axis 1) (P-S*W) ((j:ℤ)-1) := by
  by_cases he : slice P j = 0
  · exact ⟨0,zero _ _,by rw [mul_zero,sub_zero];exact hp,
      by rw [mul_zero,sub_zero];exact hb.drop_slice he⟩
  have hh := hp.leading_slice hb he
  obtain ⟨B,hB,hB'⟩ := basis (j-2*n) d
  have h₀ : Rim (m-n) (along (slice P j)*B) d :=
    ((horizontal le_rfl _).mul hB').weaken (by omega)
  refine ⟨_,h₀,hp.sub ((hu.mul h₀).weaken (by omega)),?_⟩
  have hl := hs.mul hB
  rw [Nat.add_sub_of_le hj] at hl
  rw [mul_left_comm S]
  apply (hb.sub (((along_bound _).mul hl.bound).mono (by omega))).drop_slice
  rw [slice_sub,slice_along_mul,hl.top,mul_one,sub_self]

/-- Euclidean division by a monic vertical polynomial of degree 2n
preserves both horizontal bounds, with width n deducted in the quotient. -/
theorem divide (hs : MonicY S (2*n)) (hu : Rim n S d) (hp : Rim m P d)
    (hb : Bound (axis 1) P j) (hn : n ≤ m) (h₀ : 0 < n) :
    ∃ W, Rim (m-n) W d ∧ Rim m (P-S*W) d ∧ Bound (axis 1) (P-S*W) (↑(2*n:ℕ)-1) := by
  induction j using Nat.strong_induction_on generalizing P with
  | h j ih =>
    by_cases hj : 2*n ≤ j
    · obtain ⟨W,hW,h₁,h₂⟩ := step hs hu hp hb hj hn
      obtain ⟨L,hL,h₃,h₄⟩ := ih (j-1) (by omega) h₁ (h₂.mono (by omega))
      exact ⟨W+L,hW.add hL,by rw [mul_add,← sub_sub];exact h₃,
        by rw [mul_add,← sub_sub];exact h₄⟩
    exact ⟨0,zero _ _,by rw [mul_zero,sub_zero];exact hp,
      by rw [mul_zero,sub_zero];exact hb.mono (by omega)⟩

end J2.Rim
