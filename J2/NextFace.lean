module

public import J2.Substitution

/-!
# Moving between two integer weights on finite support

At the first change of face, the old extremal terms are retained and
a new term lies strictly further in the second direction. The minimum
of finitely many positive rational slopes gives the new integer weight.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

def blend (w v : Weight) (u t : ℤ) : Weight := fun i => u * w i + t * v i

theorem wt_blend (w v : Weight) (u t : ℤ) (m : Exponent) :
    wt (blend w v u t) m = u * wt w m + t * wt v m := by
  simp only [wt_pair,blend]
  ring

variable {K : Type*} [CommRing K] {P Q : Plane K} {w v : Weight} {a b c d u t : ℤ}

theorem Bound.next (hp : Bound w P a) (hf : Bound v (face w a P) b)
    (hn : ¬Bound v P b) :
    ∃ u t : ℤ, 0 < u ∧ 0 < t ∧ Bound (blend w v u t) P (u*a + t*b) ∧
      ∃ m ∈ (face (blend w v u t) (u*a+t*b) P).support, b < wt v m := by
  let S := P.support.filter fun m => b < wt v m
  have hs : S.Nonempty := by
    unfold Bound at hn
    push Not at hn
    obtain ⟨m,hm,he⟩ := hn
    exact ⟨m,Finset.mem_filter.mpr ⟨hm,he⟩⟩
  let q := fun m : Exponent => ((a - wt w m : ℤ) : ℚ) / ((wt v m - b : ℤ) : ℚ)
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image S q hs
  obtain ⟨hm',hvm⟩ := Finset.mem_filter.mp hm
  have hu : 0 < wt v m - b := sub_pos.mpr hvm
  have ht : 0 < a - wt w m := by
    apply sub_pos.mpr
    exact lt_of_le_of_ne (hp m hm') fun e =>
      hvm.not_ge (hf m (mem_face_iff.mpr ⟨hm',e⟩))
  refine ⟨_,_,hu,ht,?_,m,mem_face_iff.mpr ⟨hm',by rw [wt_blend]; ring⟩,hvm⟩
  intro n hnp
  rw [wt_blend]
  by_cases hvn : b < wt v n
  · have hh := hmin n (Finset.mem_filter.mpr ⟨hnp,hvn⟩)
    have he := (div_le_div_iff₀ (Int.cast_pos.mpr hu : (0:ℚ) < ↑(wt v m-b))
      (Int.cast_pos.mpr (sub_pos.mpr hvn) : (0:ℚ) < ↑(wt v n-b))).mp hh
    have hle : (a-wt w m)*(wt v n-b) ≤ (a-wt w n)*(wt v m-b) := by exact_mod_cast he
    linear_combination hle
  · exact add_le_add (mul_le_mul_of_nonneg_left (hp n hnp) hu.le)
      (mul_le_mul_of_nonneg_left (le_of_not_gt hvn) ht.le)

theorem Top.subface_le (hp : Top v P c) (hf : Top v (face w a P) b) : b ≤ c :=
  hf.le fun m hm => hp.bound m (mem_face_iff.mp hm).1

theorem Top.blend_le (hp : Top v (face w a P) b) (hz : Bound (blend w v u t) P c) :
    u*a + t*b ≤ c := by
  obtain ⟨m,hm,he⟩ := hp.realized
  obtain ⟨hm',hw⟩ := mem_face_iff.mp hm
  have h := hz m hm'
  rwa [wt_blend,hw,he] at h

theorem Top.to_blend (hp : Top v (face w a P) b)
    (hz : Bound (blend w v u t) P (u*a+t*b)) :
    Top (blend w v u t) P (u*a+t*b) := by
  obtain ⟨m,hm,he⟩ := hp.realized
  obtain ⟨hm',hw⟩ := mem_face_iff.mp hm
  exact top_of_mem hz hm' (by rw [wt_blend,hw,he])

theorem Top.upper_next [IsDomain K] (hp : Top w P a) (hq : Top w Q c)
    (hf : Top v (face w a P) b) (hg : Top v (face w c Q) d)
    (hbound : Bound (blend w v u t) (P * Q) (u * (a+c) + t * (b+d))) :
    Top (blend w v u t) P (u*a+t*b) ∧ Top (blend w v u t) Q (u*c+t*d) := by
  obtain ⟨a',ha'⟩ := top_exists (blend w v u t) hp.nonzero
  obtain ⟨c',hc'⟩ := top_exists (blend w v u t) hq.nonzero
  have he := (ha'.mul hc').le hbound
  rw [mul_add,mul_add] at he
  have h₁ := hf.blend_le ha'.bound
  have h₂ := hg.blend_le hc'.bound
  exact ⟨hf.to_blend (ha'.bound.mono (by omega)),hg.to_blend (hc'.bound.mono (by omega))⟩

theorem Top.refine_mul [IsDomain K] (hp : Top w P a) (hq : Top w Q c)
    (hf : Top v (face w a P) b) (hg : Top v (face w c Q) d) :
    Top v (face w (a+c) (P*Q)) (b+d) := by
  rw [hp.bound.face_mul hq.bound]; exact hf.mul hg

end J2
