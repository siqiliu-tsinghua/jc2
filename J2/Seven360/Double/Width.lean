module

public import J2.Seven360.Double.Stride

/-! # Exterior width of the depressed column -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


omit [IsAlgClosed K] [CharZero K] in
theorem support_row {t : Exponent} (ht : t ∈ P.support) (hi : t 1 = i) :
    t 0 ≤ (slice P i).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [slice_coeff,← hi,entry,idx_eta]
  exact MvPolynomial.mem_support_iff.mp ht

omit [IsAlgClosed K] [CharZero K] in
theorem corner (hp : Bound (axis 1) P 40) (ht : (slice P 40).natDegree = 48)
    (hn : ¬Bound (dir 1 (-1)) P 8) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a+b ∧ Top (dir a b) P (48*a+40*b) ∧
      (faceCol (dir a b) (48*a+40*b) P).natDegree = 40 ∧
      ∃ d ∈ (face (dir a b) (48*a+40*b) P).support, 8 < wt (dir 1 (-1)) d := by
  have hf : Bound (dir 1 (-1)) (face (axis 1) 40 P) 8 := by
    intro d hd
    obtain ⟨hm,he⟩ := mem_face_iff.mp hd
    rw [wt_axis] at he
    have h' := support_row hm (by omega : d 1 = 40)
    rw [wt_dir]; omega
  obtain ⟨u,t,hu,ht',hb,d,hd,hh⟩ := hp.next hf hn
  have h₁ : blend (axis 1) (dir 1 (-1)) u t = dir t (u-t) := by
    funext k; fin_cases k <;> simp [blend,axis]; ring
  rw [h₁,show u*40+t*8 = 48*t+40*(u-t) by ring] at hb hd
  have he : wt (dir t (u-t)) (idx 48 40) = 48*t+40*(u-t) := by simp [wt_idx]
  have hm : idx 48 40 ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    change entry P 48 40 ≠ 0
    rw [← slice_coeff,← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at ht)
  have h := top_of_mem hb hm he
  refine ⟨t,u-t,ht',by omega,h,?_,d,hd,hh⟩
  have hl := h.faceCol_order ht'.ne' hm he
  rw [idx_right] at hl
  obtain ⟨v,hv,_,hv'⟩ := h.faceCol_term ht'.ne'
  have := hp v hv
  rw [wt_axis] at this
  omega

theorem width (h : Fraction P (y K^1*Q) 40 A R) (hb : Below P Q 40 1)
    (hp : Bound (axis 1) P 40) (ht : (slice P 40).natDegree = 48)
    (hs : (slice P 39).natDegree ≤ 47)
    (hr : (slice R 39).coeff (A.natDegree+50) ≠ 0) (hj : Face 2 3 4 3 20 P Q f J) :
    Bound (dir 1 (-1)) P 8 := by
  by_contra he
  obtain ⟨a,b,ha,hl,hw,hd,d,hd',hd''⟩ := corner hp ht he
  have hn : (slice P 40).coeff 48 ≠ 0 := by
    rw [← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at ht)
  refine half_split h hb hp ha hl hw hn hr hj hd ?_
  intro z hz
  obtain ⟨c,hc,hc'⟩ := full_multiplicity (hw.faceCol_ne ha.ne') hd hz
  by_cases hu : z = 0
  · subst z
    have hp' : PureCorner (dir a b) P 48 40 0 :=
      ⟨c,hc,by simpa [wt_idx] using hc'⟩
    have hm := pure_corner_zero ha.ne' hp'
    have hw' : wt (dir a b) (idx 48 40) = 48*a+40*b := by simp [wt_idx]
    rw [← hw'] at hd'
    rw [hm.eq hd'] at hd''
    norm_num [wt_idx] at hd''
  have hx := coeff_second_power hu (by decide : 0 < 40) hc
  rw [← hc'] at hx
  obtain ⟨m,hmem,hm⟩ := profile_hit (i := 1) hx
  obtain ⟨hm₀,hm₁⟩ := mem_face_iff.mp hmem
  have h₀ := (support_row hm₀ hm).trans hs
  have h₁ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h₀) ha.le
  rw [wt_dir,hm] at hm₁
  norm_num at hm₁ h₁
  omega

end Double

end J2.Seven360
