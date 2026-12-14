module

public import J2.Poles.OuterFacePole
public import J2.Poles.DoubleHeight

/-! # The outer face following a diagonal endpoint -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Polynomial

variable {K : Type*} [Field K] {P : Plane K} {m k l : ℕ}

/-- If the endpoint of the diagonal is not the rightmost point of the
whole support, the next face has vertical degree exactly k. -/
theorem next_from_diagonal (ht : Top (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = k) (hl : l+k = m)
    (hn : ¬ Bound (axis 0) P l) :
    ∃ (v : Weight) (L : ℤ), 0 < v 1 ∧ v 1 < v 0 ∧ L = v 0*l+v 1*k ∧
      Top v P L ∧ (faceCol v L P).natDegree = k ∧
      (faceCol v L P).rootMultiplicity 0 < k := by
  have hne : faceCol (dir 1 1) m P ≠ 0 := ht.faceCol_ne (by decide)
  rw [row_order_zero] at hk
  obtain ⟨p,hh,hy⟩ := profile_hit (i := 1) (coeff_natTrailingDegree_ne_zero.mpr hne)
  obtain ⟨hmem,hx⟩ := mem_face_iff.mp hh
  have hpk : p 1 = k := hy.trans hk
  have hpl : p 0 = l := by rw [wt_dir,mul_one,mul_one] at hx; omega
  have hh' : Bound (axis 0) (face (dir 1 1) m P) l := by
    intro t ht'
    have hh : (faceCol (dir 1 1) m P).coeff (t 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by decide) ht'
    have := natTrailingDegree_le_of_ne_zero hh
    have hh' := (mem_face_iff.mp ht').2
    rw [wt_dir,mul_one,mul_one] at hh'
    rw [wt_axis]
    omega
  obtain ⟨u,t,hu,ht',hb,d,hd,hd'⟩ := ht.bound.next hh' hn
  let v := blend (dir 1 1) (axis 0) u t
  let L := u*(m:ℤ)+t*(l:ℤ)
  have vx : v 0 = u+t := by simp [v,blend,axis]
  have vy : v 1 = u := by simp [v,blend,axis]
  have hL : L = v 0*l+v 1*k := by
    rw [vx,vy]
    unfold L
    rw [← hl,Nat.cast_add]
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
    rw [wt_dir,mul_one,mul_one] at hh
    omega
  have hdg : (faceCol v L P).natDegree = k := by
    apply le_antisymm
    · obtain ⟨s,hs,he,hy'⟩ := htop.faceCol_term (by omega)
      exact hy' ▸ (hbound s (mem_face_iff.mpr ⟨hs,he⟩)).1
    · rw [← hpk]
      exact htop.faceCol_order (by omega) hmem (by rw [wt_blend,wt_axis,hx,hpl])
  refine ⟨v,L,by omega,by omega,hL,htop,hdg,?_⟩
  rw [row_order_zero]
  have hh : (faceCol v L P).coeff (d 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by omega) hd
  exact (natTrailingDegree_le_of_ne_zero hh).trans_lt ((hbound d hd).2 (by omega))

theorem next_diagonal (hv : idx 0 m ∈ P.support) (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = k) (hl : l+k = m)
    (hn : ¬ Bound (axis 0) P l) :
    ∃ (v : Weight) (L : ℤ), 0 < v 1 ∧ v 1 < v 0 ∧ L = v 0*l+v 1*k ∧
      Top v P L ∧ (faceCol v L P).natDegree = k ∧
      (faceCol v L P).rootMultiplicity 0 < k := by
  exact next_from_diagonal (top_of_mem (by simpa [Level] using hp) hv (by simp [wt_idx])) hk hl hn

end J2.Poles
