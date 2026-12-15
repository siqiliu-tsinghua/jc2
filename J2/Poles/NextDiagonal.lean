module

public import J2.Poles.OuterFacePole
public import J2.Poles.DoubleHeight

/-! # The outer face following a diagonal endpoint -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Polynomial

variable {K : Type*} [Field K] {P : Plane K} {m k l : ℕ}

/-- If the endpoint of an integral face is not the rightmost point of the
whole support, the next face has vertical degree exactly k. -/
theorem next_from_integral {n : ℕ} (hn' : 0 < n) (ht : Top (dir n 1) P m)
    (hk : (faceCol (dir n 1) m P).rootMultiplicity 0 = k) (hl : l*n+k = m)
    (hn : ¬ Bound (axis 0) P l) :
    ∃ (v : Weight) (L : ℤ), 0 < v 1 ∧ n*v 1 < v 0 ∧ L = v 0*l+v 1*k ∧
      Top v P L ∧ (faceCol v L P).natDegree = k ∧
      (faceCol v L P).rootMultiplicity 0 < k := by
  have hne : faceCol (dir n 1) m P ≠ 0 := ht.faceCol_ne (by simp; omega)
  rw [row_order_zero] at hk
  obtain ⟨p,hh,hy⟩ := profile_hit (i := 1) (coeff_natTrailingDegree_ne_zero.mpr hne)
  obtain ⟨hmem,hx⟩ := mem_face_iff.mp hh
  have hpk : p 1 = k := hy.trans hk
  have he : (l:ℤ)*n+k = m := by exact_mod_cast hl
  have hn₀ : (0:ℤ) < n := by omega
  have hpl : p 0 = l := by
    rw [wt_dir,mul_one,hpk] at hx
    exact_mod_cast mul_right_cancel₀ hn₀.ne' (show (p 0:ℤ)*n = l*(n:ℤ) by omega)
  have hh' : Bound (axis 0) (face (dir n 1) m P) l := by
    intro t ht'
    have hh : (faceCol (dir n 1) m P).coeff (t 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by simp; omega) ht'
    have := natTrailingDegree_le_of_ne_zero hh
    have hh' := (mem_face_iff.mp ht').2
    rw [wt_dir,mul_one] at hh'
    rw [wt_axis]
    exact le_of_mul_le_mul_right (by omega) hn₀
  obtain ⟨u,t,hu,ht',hb,d,hd,hd'⟩ := ht.bound.next hh' hn
  let v := blend (dir n 1) (axis 0) u t
  let L := u*(m:ℤ)+t*(l:ℤ)
  have vx : v 0 = u*n+t := by simp [v,blend,axis]
  have vy : v 1 = u := by simp [v,blend,axis]
  have hL : L = v 0*l+v 1*k := by
    rw [vx,vy]
    unfold L
    rw [← he]
    ring
  change Bound v P L at hb
  change d ∈ (face v L P).support at hd
  have htop : Top v P L := ⟨hb,support_nonempty.mp ⟨d,hd⟩⟩
  rw [wt_axis] at hd'
  have hbound (s : Exponent) (hs : s ∈ (face v L P).support) :
      s 1 ≤ k ∧ (l < s 0 → s 1 < k) := by
    obtain ⟨hs,he⟩ := mem_face_iff.mp hs
    have hh := ht.bound _ hs
    rw [wt_blend,wt_axis] at he
    have hx' : (l:ℤ) ≤ s 0 := le_of_mul_le_mul_left
      (by have := mul_le_mul_of_nonneg_left hh hu.le; unfold L at he; omega : t*(l:ℤ) ≤ t*s 0) ht'
    rw [wt_dir,mul_one] at hh
    refine ⟨?_,fun h => ?_⟩
    · have := mul_le_mul_of_nonneg_right hx' hn₀.le
      omega
    have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr h) hn₀
    omega
  have vx' := mul_pos hu hn₀
  have hx' : 0 < v 0 := by rw [vx]; omega
  have hdg : (faceCol v L P).natDegree = k := by
    apply le_antisymm
    · obtain ⟨s,hs,he,hy'⟩ := htop.faceCol_term (by omega)
      exact hy' ▸ (hbound s (mem_face_iff.mpr ⟨hs,he⟩)).1
    · rw [← hpk]
      exact htop.faceCol_order (by omega) hmem (by rw [wt_blend,wt_axis,hx,hpl])
  refine ⟨v,L,by omega,by rw [vx,vy,mul_comm (n:ℤ)]; omega,hL,htop,hdg,?_⟩
  rw [row_order_zero]
  have hh : (faceCol v L P).coeff (d 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by omega) hd
  exact (natTrailingDegree_le_of_ne_zero hh).trans_lt ((hbound d hd).2 (by omega))

/-- If the endpoint of the diagonal is not the rightmost point of the
whole support, the next face has vertical degree exactly k. -/
theorem next_from_diagonal (ht : Top (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = k) (hl : l+k = m)
    (hn : ¬ Bound (axis 0) P l) :
    ∃ (v : Weight) (L : ℤ), 0 < v 1 ∧ v 1 < v 0 ∧ L = v 0*l+v 1*k ∧
      Top v P L ∧ (faceCol v L P).natDegree = k ∧
      (faceCol v L P).rootMultiplicity 0 < k := by
  simpa using next_from_integral (by decide : 0 < 1) ht hk (by simpa) hn

theorem next_diagonal (hv : idx 0 m ∈ P.support) (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = k) (hl : l+k = m)
    (hn : ¬ Bound (axis 0) P l) :
    ∃ (v : Weight) (L : ℤ), 0 < v 1 ∧ v 1 < v 0 ∧ L = v 0*l+v 1*k ∧
      Top v P L ∧ (faceCol v L P).natDegree = k ∧
      (faceCol v L P).rootMultiplicity 0 < k := by
  exact next_from_diagonal (top_of_mem (by simpa [Level] using hp) hv (by simp [wt_idx])) hk hl hn

end J2.Poles
