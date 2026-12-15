module

public import J2.ElevenFive.Pull
public import J2.Light.Third

/-! # No constant term in the reversed arc gives zero cubic translation -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Moment Residue Light ElevenFive

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}


variable {p u : Polynomial K}

/-- Truncate the inverse arc without introducing a constant translation. -/
theorem truncate_zero (hd : 0 < n) (hp : p.eval 0 = 0)
    (hv : x K^m ∣ subst (x K) (x K^n*y K+along p) P) :
    ∃ q : Polynomial K, q.natDegree < n ∧ q.eval 0 = 0 ∧
      x K^m ∣ subst (x K) (x K^n*y K+along q) P := by
  let q := p %ₘ X^n
  let u := p /ₘ X^n
  have hh : (X:Polynomial K)^n ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [natDegree_X_pow,natDegree_one] at this
    omega
  have he : q+X^n*u = p := modByMonic_add_div p _
  refine ⟨q,by simpa [q] using natDegree_modByMonic_lt p (monic_X_pow n) hh,?_,?_⟩
  · simpa [hd.ne',hp] using congrArg (Polynomial.eval 0) he
  have h := map_dvd (subst (x K) (y K-along u)) hv
  rw [map_pow,subst_x,subst_subst,subst_x,map_add,map_mul,map_pow,subst_x,
    subst_y,subst_along,← he,map_add,map_mul,map_pow,along_X] at h
  rwa [show x K^n*(y K-along u)+(along q+x K^n*along u) = x K^n*y K+along q by ring] at h

theorem reverse_zero (hd : 0 < n) (hp : p.eval 0 = 0)
    (he : reindex (axis 0) n 1 (x K^n*y K+along p) = y K+along u) : u.coeff n = 0 := by
  have hz : border (x K^n*y K+along p) = 0 := by simp [border_along,hd.ne',hp]
  have hu : slice (y K+along u) 0 = u := by
    rw [slice_add,slice_along,show slice (y K) 0 = 0 by
      simpa using slice_y_pow (K := K) 1 0,ite_eq_left rfl,zero_add]
  rw [← hu,← he,slice_coeff]
  by_contra hn
  obtain ⟨e,he',hh⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_axis,idx_eq_iff] at hh
  have h₀ := congrArg (fun q => coeff q (e 1)) hz
  rw [border_coeff,coeff_zero] at h₀
  have ht : e = idx 0 (e 1) := exp_ext (by rw [idx_left]; omega) (by rw [idx_right])
  exact MvPolynomial.mem_support_iff.mp he' (by rw [ht]; exact h₀)

theorem shear [CharZero K] (h : Frame 3 P) (ha : Far P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧ u.coeff 3 = 0 ∧
      Bound (axis 0) (translateY u (angular 3 P)) (↑(3:ℕ)) := by
  rcases ha with ha|⟨s,l,p,hs,hl,he,hp,hf,hd⟩
  · refine ⟨0,by simp,by simp,?_⟩
    rw [translateY,map_zero,add_zero,subst_id]
    intro d hd
    obtain ⟨v,hv,rfl⟩ := angular_hit h hd
    have ht := ha v hv
    rw [wt_dir,dir_one] at ht
    rw [wt_axis,idx_left]
    omega
  obtain ⟨q,hq,ht⟩ := invert_arc p l
  have hh := dual_dvd hs hl h.box hf (by omega) hd ht (hq.trans_ne hp)
  rw [he] at hh
  obtain ⟨q',hq',hz,hd'⟩ := truncate_zero (by decide) (by simp [hs.ne']) hh
  obtain ⟨u,hu,hr⟩ := reverse_translate hq'
  exact ⟨u,hu,reverse_zero (by decide) hz hr,h.bound.swap_fixed hq' hd' hr⟩

theorem width [CharZero K] [IsAlgClosed K] (h : Data P Q R f J) (hp : Frame 3 P)
    (ha : Far P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧ u.coeff 3 = 0 ∧
      let U := translateY u (angular 3 P)
      (3*border U*coeffX U 2 - coeffX U 1^2).natDegree ≤ 16 ∧
      (27*border U^2*coeffX U 3 - 9*border U*coeffX U 1*coeffX U 2 +
        2*coeffX U 1^3).natDegree ≤ 24 := by
  obtain ⟨u,hu,hz,hb⟩ := shear hp ha
  obtain ⟨T,ht,h₀,h₁⟩ := h.light
  obtain ⟨v,hh⟩ := hp.probe (by decide) (by decide) ht h₀ h₁ u
  exact ⟨u,hu,hz,v.reflected_cubic (a := 4) (by decide) hb (hp.vertical.translateY u) hh,
    v.reflected_third (a := 4) (by decide) hb (hp.vertical.translateY u) hh⟩

end J2.ElevenThird
