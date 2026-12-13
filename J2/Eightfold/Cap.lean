module

public import J2.Eightfold.Gap

/-! # After a trivial half-slope the first coordinate has degree at most six -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {f : Polynomial K} {J : K}

namespace Data
variable (h : Data P Q R f J)
include h

theorem third (hp : Level (dir 2 1) P 24) (hm : MonoRow (dir 2 1) P 24) :
    Level (dir 3 1) P 24 := by
  have hh := (hm.top (dir 3 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 2 1) (dir 3 1) u t
  have hx : v 0 = 2*u+3*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑(24:ℕ)*dir 2 1 1)+t*(↑(24:ℕ)*dir 3 1 1) =
      ↑(24:ℕ)*v 1 by rw [hy]; simp; ring] at hb hd
  have hv : 0 < v 1 := by omega
  have hp' : Level v P 24 := hb
  have hv' : 0 < v 0 := by omega
  have ht' := top_of_mem hp' h.vertex (by simp [wt_idx])
  have hg : (faceCol v (24*v 1) P).natDegree = 24 :=
    hp'.faceCol_degree h.vertex hv' hv
  have hl : d 1 < 24 := by
    have he := (mem_face_iff.mp hd).2
    rw [wt_pair] at he
    change (d 0:ℤ)*v 0 + d 1*v 1 = 24*v 1 at he
    rw [wt_dir,dir_one] at hlt
    by_contra! h'
    have hc := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h') hv.le
    norm_num only [Nat.cast_ofNat] at hc
    have hu' := mul_nonneg (Int.natCast_nonneg (d 0)) hv'.le
    have hd₀ : (d 0:ℤ)*v 0 = 0 := by omega
    have := (mul_eq_zero.mp hd₀).resolve_right hv'.ne'
    have : (d 1:ℤ) = 24 := mul_right_cancel₀ hv.ne' (by omega)
    omega
  have hlt' : (faceCol v (24*v 1) P).rootMultiplicity 0 < (faceCol v (24*v 1) P).natDegree := by
    rw [row_order_zero,hg]
    exact (Polynomial.natTrailingDegree_le_of_ne_zero (profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) hv'.ne' hd)).trans_lt hl
  obtain ⟨z,_,hz,hz'⟩ := (gap hv (by omega) (by omega) (by omega)).order_at_zero
    (show faceCol v (24*v 1) P ≠ 0 from ht'.faceCol_ne hv'.ne') hlt'
  have := h.outer.2 hv hv'.ne' (by omega) ht' z
  change 6 ∣ (faceCol v (24*v 1) P).rootMultiplicity z at this
  omega

theorem cap (hp : Level (dir 3 1) P 24) : Bound (axis 0) P 6 := by
  have ht : Top (dir 3 1) P 24 := top_of_mem hp h.vertex (by simp [wt_idx])
  let g := faceCol (dir 3 1) 24 P
  have hd : g.natDegree = 24 := hp.faceCol_degree h.vertex (by decide) (by decide)
  have hn : g ≠ 0 := ht.faceCol_ne (by decide)
  have h₀ : g.rootMultiplicity 0 = 6 ∨ g.rootMultiplicity 0 = 24 := by
    have h₁ : 3*6 ∣ g.natDegree-g.rootMultiplicity 0 := by
      refine orbit_degree (by decide) hn ?_ (h.outer.2 (by decide) (by decide) (by decide) ht)
      intro i hi
      obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
      have hh := (mem_face_iff.mp hd).2
      rw [wt_dir,he] at hh
      omega
    have := order_le_degree g 0
    omega
  rw [row_order_zero] at h₀
  obtain ⟨p,hv,hy⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  obtain ⟨hv,hx⟩ := mem_face_iff.mp hv
  rw [wt_dir] at hx
  change p 1 = g.natTrailingDegree at hy
  have hcase : p 0 = 0 ∧ p 1 = 24 ∨ p 0 = 6 ∧ p 1 = 6 := by omega
  have hfirst : Bound (axis 0) (face (dir 3 1) 24 P) (p 0) := by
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
  let v := blend (dir 3 1) (axis 0) u t
  let L := u*24+t*(p 0:ℤ)
  have vx : v 0 = u*3+t := by simp [v,blend,axis]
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
  have hx' : 3*v 1 < v 0 := by omega
  have hn' := htop.faceCol_ne (by omega)
  have hdv := h.outer.2 hpos (by omega) hL htop
  rcases hcase with ⟨hp₀,hp₁⟩|⟨hp₀,hp₁⟩
  · have hlt : v 0 < 4*v 1 := by
      unfold L at hL
      rw [hp₀,Nat.cast_zero,mul_zero] at hL
      omega
    obtain ⟨z,_,hz,hh⟩ := (gap hpos (by omega) hlt (by omega)).order_at_zero hn' hord
    have := hdv z
    omega
  · obtain ⟨z,_,hz,hh⟩ :=
      (faceCol_gaps hpos (by omega) L P).order_at_zero hn' hord
    have := hdv z
    omega

end Data
end J2.Eightfold
