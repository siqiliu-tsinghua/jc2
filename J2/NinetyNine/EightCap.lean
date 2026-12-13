module

public import J2.NinetyNine.EightOuter

/-! # A bound on X-degree beyond the half-integral slope -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine
open MvPolynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A : ℤ} {l : ℕ}

/-- An edge of slope strictly between 1/3 and 1/2 has no two
ordinates at distance one, two or three. -/
theorem four_gap (hw : 0 < w 1) (hx : 2*w 1 < w 0) (hu : w 0 < 3*w 1) :
    Gaps 4 (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have h₃ : (t 0:ℤ) < d 0 := lt_of_mul_lt_mul_right
    (by have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) hw; omega) (by omega : 0 ≤ w 0)
  have h₄ : (i:ℤ)+2 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+1 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
  have h₅ : (t 0:ℤ)+1 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hu + mul_le_mul_of_nonneg_right
      (show (i:ℤ)+3 ≤ j by omega) hw.le) (by omega : 0 ≤ w 0)
  have h₆ : (i:ℤ)+4 < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 2*hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+2 ≤ d 0 by omega) (by omega : 0 ≤ w 0)) hw.le
  omega

variable [CharZero K] [IsAlgClosed K]
namespace Data
variable (h : Data 8 P Q R f J)
include h

theorem odd (hp : Level (dir 2 1) P 18) :
    0 < (faceCol (dir 2 1) 18 P).rootMultiplicity 0 := by
  by_contra! hn
  have ht : Top (dir 2 1) P 18 := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne (by decide)
  rw [row_order_zero] at hn
  have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hc
  obtain ⟨hd,hw⟩ := mem_face_iff.mp hd
  rw [wt_dir] at hw
  have hb : Bound (dir 3 1) P 27 := by
    intro t ht
    have hl := hp t ht
    norm_num [wt_dir] at hl ⊢
    omega
  have hu : Top (dir 3 1) P 27 := top_of_mem hb hd (by rw [wt_dir]; omega)
  obtain ⟨_,_,hh⟩ := h.guide (by decide) (by decide) hu
  omega

theorem cap (hp : Level (dir 2 1) P 18) : Bound (axis 0) P 6 := by
  have ht : Top (dir 2 1) P 18 := top_of_mem hp h.vertex (by simp [wt_idx])
  let g := faceCol (dir 2 1) 18 P
  have hd : g.natDegree = 18 := hp.faceCol_degree h.vertex (by decide) (by decide)
  have hn : g ≠ 0 := ht.faceCol_ne (by decide)
  have h₀ : g.rootMultiplicity 0 = 6 ∨ g.rootMultiplicity 0 = 18 := by
    have h₁ : 6 ∣ g.rootMultiplicity 0 := h.outer.2 (by decide) (by decide) (by decide) ht 0
    have h₂ : g.rootMultiplicity 0 ≠ 12 :=
      h.no_twelve (by decide) (by decide) (by decide) hp 0
    have h₃ : 0 < g.rootMultiplicity 0 := h.odd hp
    have := order_le_degree g 0
    omega
  rw [row_order_zero] at h₀
  obtain ⟨p,hv,hy⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  obtain ⟨hv,hx⟩ := mem_face_iff.mp hv
  rw [wt_dir] at hx
  change p 1 = g.natTrailingDegree at hy
  have hcase : p 0 = 0 ∧ p 1 = 18 ∨ p 0 = 6 ∧ p 1 = 6 := by omega
  have hfirst : Bound (axis 0) (face (dir 2 1) 18 P) (p 0) := by
    intro t ht'
    have hh : g.coeff (t 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by decide) ht'
    have := Polynomial.natTrailingDegree_le_of_ne_zero hh
    have hh' := (mem_face_iff.mp ht').2
    rw [wt_dir] at hh'
    rw [wt_axis]
    omega
  by_contra hnot
  have hnot' : ¬Bound (axis 0) P (p 0) := fun hb => hnot (hb.mono (by omega))
  obtain ⟨u,t,hu,ht',hb,d,hmem,hd'⟩ := ht.bound.next hfirst hnot'
  let v := blend (dir 2 1) (axis 0) u t
  let L := u*18+t*(p 0:ℤ)
  have vx : v 0 = u*2+t := by simp [v,blend,axis]
  have vy : v 1 = u := by simp [v,blend,axis]
  change Bound v P L at hb
  change d ∈ (face v L P).support at hmem
  have htop : Top v P L := ⟨hb,support_nonempty.mp ⟨d,hmem⟩⟩
  rw [wt_axis] at hd'
  have hbound (s : Exponent) (hs : s ∈ (face v L P).support) :
      p 0 ≤ s 0 ∧ s 1 ≤ p 1 ∧ (p 0 < s 0 → s 1 < p 1) := by
    obtain ⟨hs,he⟩ := mem_face_iff.mp hs
    have hh := ht.bound _ hs
    rw [wt_blend,wt_axis] at he
    have hx' : (p 0:ℤ) ≤ s 0 := le_of_mul_le_mul_left
      (by have := mul_le_mul_of_nonneg_left hh hu.le; unfold L at he; omega : t*(p 0:ℤ) ≤ t*s 0) ht'
    rw [wt_dir] at hh
    omega
  have hdegree : (faceCol v L P).natDegree ≤ p 1 := by
    obtain ⟨s,hs,he,hy'⟩ := htop.faceCol_term (by omega)
    exact hy' ▸ (hbound s (mem_face_iff.mpr ⟨hs,he⟩)).2.1
  have hdeg' : p 1 ≤ (faceCol v L P).natDegree := htop.faceCol_order (by omega) hv (by
    rw [wt_blend,wt_axis,wt_dir,hx])
  have hord : (faceCol v L P).rootMultiplicity 0 < (faceCol v L P).natDegree := by
    rw [row_order_zero]
    have hh : (faceCol v L P).coeff (d 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) (by omega) hmem
    exact (Polynomial.natTrailingDegree_le_of_ne_zero hh).trans_lt
      (((hbound d hmem).2.2 (by omega)).trans_le hdeg')
  have hL : v 0*6 < L := by
    by_contra! hle
    apply hnot
    intro s hs
    have hh := hb _ hs
    rw [wt_pair] at hh
    rw [wt_axis]
    apply le_of_mul_le_mul_right _ (by omega : 0 < v 0)
    have := mul_nonneg (Int.natCast_nonneg (s 1)) (by omega : 0 ≤ v 1)
    omega
  have hpos : 0 < v 1 := by omega
  have hx' : 2*v 1 < v 0 := by omega
  have hn' := htop.faceCol_ne (by omega)
  have hdv := h.outer.2 hpos (by omega) hL htop
  rcases hcase with ⟨hp₀,hp₁⟩|⟨hp₀,hp₁⟩
  · have hlt : v 0 < 3*v 1 := by
      unfold L at hL
      rw [hp₀,Nat.cast_zero,mul_zero] at hL
      omega
    obtain ⟨z,_,hz,hh⟩ := (four_gap hpos hx' hlt).order_at_zero hn' hord
    have := hdv z
    omega
  · obtain ⟨z,_,hz,hh⟩ :=
      (faceCol_gaps hpos (by omega) L P).order_at_zero hn' hord
    have := hdv z
    omega

end Data
end J2.NinetyNine
