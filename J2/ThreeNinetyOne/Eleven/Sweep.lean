module

public import J2.ThreeNinetyOne.Eleven.Right

/-! # Moving a group of twenty-four down the three integer directions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

omit [CharZero K] [IsAlgClosed K] in
theorem endpoint
    (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity 0 = 24) :
    idx 48 24 ∈ P.support ∧ Bound (dir 1 1) (face (dir 1 2) 96 P) 72 := by
  have hn : faceCol (dir 1 2) 96 P ≠ 0 := fun hh => by simp [hh] at ho
  rw [row_order_zero] at ho
  obtain ⟨p,hh,hy⟩ := profile_hit (i := 1) (coeff_natTrailingDegree_ne_zero.mpr hn)
  obtain ⟨hmem,hx⟩ := mem_face_iff.mp hh
  have hpk : p 1 = 24 := hy.trans ho
  rw [wt_dir] at hx
  have hpl : p 0 = 48 := by omega
  refine ⟨by rw [← hpl,← hpk,idx_eta]; exact hmem,?_⟩
  intro t ht
  have hcoeff : (faceCol (dir 1 2) 96 P).coeff (t 1) ≠ 0 :=
    profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) (by decide) ht
  have := natTrailingDegree_le_of_ne_zero hcoeff
  have he := (mem_face_iff.mp ht).2
  rw [wt_dir] at he ⊢
  omega

theorem Input.diagonal_group (h : Input P Q R β J) (hp : Bound (dir 1 2) P 96)
    (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity 0 = 24) :
    ∃ b : K, CornerBound (dir 1 1) P 48 24 ∧ PureCorner (dir 1 1) P 48 24 b := by
  obtain ⟨hv,hh⟩ := endpoint ho
  have hb : CornerBound (dir 1 1) P 48 24 := by
    rw [CornerBound,wt_idx]
    norm_num
    by_contra hn
    obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
    let v := blend (dir 1 2) (dir 1 1) u t
    have hx : v 0 = u+t := by simp [v,blend]
    have hy : v 1 = u*2+t := by simp [v,blend]
    have he : u*96+t*72 = wt v (idx 48 24) := by rw [wt_idx,hx,hy]; push_cast; ring
    rw [he] at hb hd
    obtain ⟨z,hz⟩ := h.right.pure hp hv (w := v) (by omega) (by omega) (by omega) hb
    have hm := hz.trivial (by decide)
      (blend_not_dvd (v := dir 1 1) (w := dir 1 2) rfl (by decide) hu ht) (by omega)
    rw [hm.eq hd] at hlt
    norm_num [wt_idx] at hlt
  obtain ⟨b,hb'⟩ := h.right.pure hp hv (by decide) (by decide) (by decide) hb
  exact ⟨b,hb,hb'⟩

theorem Input.horizontal_group (h : Input P Q R β J) (hp : Bound (dir 1 2) P 96)
    (hb : CornerBound (dir 1 1) P 48 24) (hf : MonoCorner (dir 1 1) P 48 24) :
    ∃ c : K, CornerBound (dir 1 0) P 48 24 ∧ PureCorner (dir 1 0) P 48 24 c := by
  have hv := (mem_face_iff.mp hf.mem).1
  have ha : CornerBound (dir 1 0) P 48 24 := by
    refine advance_corner hb hf (by decide) (by decide) rfl (by decide) ?_
    intro u t hu ht hl
    apply h.right.pure hp hv _ _ _ hl <;> simp [blend] <;> omega
  obtain ⟨c,hc⟩ := h.right.pure hp hv (by decide) (by decide) (by decide) ha
  exact ⟨c,ha,hc⟩

theorem Right.down (h : Right P Q) (hp : Bound (dir 1 2) P 96)
    (hb : CornerBound (dir 1 0) P 48 24) (hf : MonoCorner (dir 1 0) P 48 24) :
    Bound (dir 1 (-1)) P 24 ∧ Bound (dir 1 (-1)) Q 30 := by
  have hv := (mem_face_iff.mp hf.mem).1
  have ha : CornerBound (dir 1 (-1)) P 48 24 := by
    refine advance_corner hb hf (by decide) (by decide) rfl (by decide) ?_
    intro u t hu ht hl
    apply h.pure hp hv _ _ _ hl <;> simp [blend] <;> omega
  rw [CornerBound,wt_idx] at ha
  norm_num at ha
  exact ⟨ha,h.partner ha⟩

end J2.ThreeNinetyOne.Eleven
