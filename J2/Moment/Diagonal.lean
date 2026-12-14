module

public import J2.Moment.Reflection
public import J2.Residue.Common

/-! # The diagonal of a rectangle at the reciprocal axis -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial Residue

variable {K : Type*} [Field K] {P : Plane K} {m M l : ℕ} {z : K}

abbrev blow (P : Plane K) (m : ℕ) := reindex (inward 1 1) (-(m:ℤ)) 1 P

theorem Box.diagonal_turn_bound (_h : Box P m M) (hp : Bound (dir 1 1) P M) :
    Bound (inward 1 1) (turn m M P) (-(m:ℤ)) := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := turn_hit ht
  have := hp d hd
  rw [wt_dir,mul_one,mul_one] at this
  rw [wt_inward,idx_left,idx_right]
  omega

theorem Box.face (h : Box P m M) (hp : Bound (dir 1 1) P M) (hm : m ≤ M) :
    faceCol (dir 1 1) M P = X^(M-m)*border (blow (turn m M P) m) := by
  have ht := h.diagonal_turn_bound hp
  have hf (j : ℕ) (hj : j < M-m ∨ M < j) : (faceCol (dir 1 1) M P).coeff j = 0 := by
    by_contra hn
    obtain ⟨d,hd,rfl⟩ := profile_hit (i := 1) hn
    obtain ⟨hd,hw⟩ := mem_face_iff.mp hd
    have hh := h.left _ hd
    rw [wt_axis] at hh
    rw [wt_dir] at hw
    omega
  ext j
  rw [coeff_X_pow_mul']
  split
  next hj =>
    rw [border_coeff]
    change _ = entry (blow (turn m M P) m) 0 (j-(M-m))
    by_cases hl : j ≤ M
    · have he : wt (dir 1 1) (idx (M-j) j) = M := by rw [wt_dir,idx_left,idx_right]; omega
      have hc := profile_coeff (homogeneous_face _ _ P) (by decide : (1:Fin 2) ≠ 0)
        (by decide) he
      rw [idx_right,coeff_face,ite_eq_left he] at hc
      rw [faceCol,col,hc]
      change entry P (M-j) j = _
      rw [← h.read (u := M-j) (v := j-(M-m)) (by omega) (Nat.add_sub_of_le hl)]
      have hu := entry_zoom 1 (by decide : 0 < 1) (turn m M P) (M-j) (j-(M-m))
      rw [zoom_eq (a := 1) (b := 1) ht,
        show 1*(M-j)+1*(j-(M-m)) = 0+m by omega,entry_pad] at hu
      exact hu.symm
    rw [hf j (.inr (by omega))]
    by_contra hn
    obtain ⟨u,_,he⟩ := reindex_hit (P := turn m M P) (w := inward 1 1)
      (R := -(m:ℤ)) (i := 1) (MvPolynomial.mem_support_iff.mpr (Ne.symm hn))
    rw [idx_eq_iff,wt_inward] at he
    omega
  next hj => exact hf j (.inl (by omega))

theorem Box.start (h : Box P m M) (hp : Bound (dir 1 1) P M) (hm : m ≤ M)
    (hz : z ≠ 0) (hr : (faceCol (dir 1 1) M P).rootMultiplicity z = m) (hn : 0 < m) :
    Starts (center z (blow (turn m M P) m)) m := by
  rw [h.face hp hm] at hr
  have hf : X^(M-m)*border (blow (turn m M P) m) ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_zero] at hr
    omega
  rw [rootMultiplicity_mul hf,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),zero_add] at hr
  constructor <;> rw [border_center]
  · exact mt comp_X_add_C_eq_zero_iff.mp (right_ne_zero_of_mul hf)
  exact (rootMultiplicity_eq_natTrailingDegree ..).symm.trans hr

theorem lift_width (hp : Bound (inward 1 1) P (-(m:ℤ)))
    (hg : ∃ p, Light.Deep l (l*m) (translateY p (blow P m))) :
    ∃ G, Light.Deep (l+1) ((l+1)*m) (move G P) := by
  have hzero : center 0 P = P := by simp [center]
  have h₁ : Bound (inward 1 1) (center 0 P) (-(m:ℤ)) := by rwa [hzero]
  have h₂ : RegularAt (blow (center 0 P) m) m l := by
    obtain ⟨p,hp'⟩ := hg
    rw [hzero]
    refine ⟨p,?_⟩
    have hu := zoom_eq (a := l) (b := 1) hp'
    rw [zoom,translateY,pow_one,subst_subst,subst_x,map_add,subst_y,subst_along] at hu
    exact ⟨_,hu⟩
  obtain ⟨p,hd⟩ := (RegularAt.lift h₁ h₂).deep
  exact ⟨-p,by simpa [move,moveY] using hd⟩

end J2.Moment
