module

public import J2.Seven360.Fourth.Slope
public import J2.Seven360.Double.Width

/-! # The first side of the monic depressed denominator -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


omit [IsAlgClosed K] [CharZero K] in
theorem corner (hp : MonicY P 48)
    (hn : ¬Bound (dir 1 1) P 48) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ Top (dir a b) P (48*b) ∧
      (faceCol (dir a b) (48*b) P).natDegree = 48 ∧
      ∃ d ∈ (face (dir a b) (48*b) P).support, 48 < wt (dir 1 1) d := by
  have hf : Bound (dir 1 1) (face (axis 1) 48 P) 48 := by
    intro d hd
    obtain ⟨hm,he⟩ := mem_face_iff.mp hd
    rw [wt_axis] at he
    have h' := Double.support_row hm (by omega : d 1 = 48)
    rw [hp.top,natDegree_one] at h'
    rw [wt_dir]; omega
  obtain ⟨u,t,hu,ht',hb,d,hd,hh⟩ := hp.bound.next hf hn
  have h₁ : blend (axis 1) (dir 1 1) u t = dir t (u+t) := by
    funext k; fin_cases k <;> simp [blend,axis]
  rw [h₁,show u*↑(48:ℕ)+t*48 = 48*(u+t) by push_cast;ring] at hb hd
  have he : wt (dir t (u+t)) (idx 0 48) = 48*(u+t) := by simp [wt_idx]
  have hm : idx 0 48 ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    change entry P 0 48 ≠ 0
    rw [← slice_coeff,hp.top,coeff_one_zero]
    exact one_ne_zero
  have h := top_of_mem hb hm he
  refine ⟨t,u+t,ht',by omega,h,?_,d,hd,hh⟩
  have hl := h.faceCol_order ht'.ne' hm he
  rw [idx_right] at hl
  obtain ⟨v,hv,_,hv'⟩ := h.faceCol_term ht'.ne'
  have := hp.bound v hv
  rw [wt_axis] at this
  omega

omit [IsAlgClosed K] in
theorem ridge (hp : MonicY P 48)
    (hs : (slice P 47).natDegree ≤ 1) (he : ¬Bound (dir 1 1) P 48) :
    ∃ a b : ℤ, Ridge P a b := by
  obtain ⟨a,b,ha,hl,hw,hd,d,hd',hd''⟩ := corner hp he
  refine ⟨a,b,ha,hl,hw,hd,?_⟩
  intro z hz
  obtain ⟨c,hc,hc'⟩ := full_multiplicity (hw.faceCol_ne ha.ne') hd hz
  by_cases hu : z = 0
  · subst z
    have hp' : PureCorner (dir a b) P 0 48 0 :=
      ⟨c,hc,by simpa [wt_idx] using hc'⟩
    have hm := pure_corner_zero ha.ne' hp'
    have hw' : wt (dir a b) (idx 0 48) = 48*b := by simp [wt_idx]
    rw [← hw'] at hd'
    rw [hm.eq hd'] at hd''
    norm_num [wt_idx] at hd''
  have hx := coeff_second_power hu (by decide : 0 < 48) hc
  rw [← hc'] at hx
  obtain ⟨m,hmem,hm⟩ := profile_hit (i := 1) hx
  obtain ⟨hm₀,hm₁⟩ := mem_face_iff.mp hmem
  have h₀ := (Double.support_row hm₀ hm).trans hs
  have h₁ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h₀) ha.le
  rw [wt_dir,hm] at hm₁
  norm_num at hm₁ h₁
  omega

omit [IsAlgClosed K] [CharZero K] in
theorem Ridge.level {a b : ℤ} (t : Ridge P a b) (h : b = a*2) :
    Bound (dir 1 2) P 96 ∧
      border (invert 2 48 P) = faceCol (dir a b) (48*b) P := by
  have hw (d : Exponent) : wt (dir a b) d = a * wt (dir 1 2) d := by
    rw [wt_dir,wt_dir,h];ring
  have he : 48*b = a*96 := by rw [h];ring
  have ht := t.top.bound.rescale t.ha hw he
  refine ⟨ht,?_⟩
  change border (reindex (dir 1 2) 96 1 P) = _
  rw [ht.border_reindex,faceCol,rescale_face t.ha.ne' hw he]

end Fourth

end J2.Seven360
