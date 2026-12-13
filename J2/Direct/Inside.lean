module

public import J2.Direct.Reverse

/-! # The four inner translations on the reversed table -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct

variable {K : Type*} [Field K] {P Q W : Plane K} {J : K} {m n k r s : ℕ} {w : Weight}

theorem height_bound (hp : Level (high k) P m) : Bound (axis 1) P m := by
  intro d hd
  have ht := hp d hd
  rw [high,wt_dir,dir_one] at ht
  rw [wt_axis]
  apply le_of_mul_le_mul_right _ (by omega : (0:ℤ) < (↑(4*k+1:ℕ):ℤ))
  exact (le_add_of_nonneg_left (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))).trans ht

theorem offset_high (hp : Level (high k) P m) (ho : Offset W 3) :
    Level (high k) (slide W P) m :=
  hp.subst (bound_x _ _) (ho.bound (by rw [high,dir_zero]; omega) (by rw [high,dir_zero,dir_one]; omega))

theorem Frame.jbound (h : Frame k r s P Q J) (ho : Offset W 3) (hw : w 0 < 0) (hy : w 1 ≤ 0) :
    Bound w (localJac (↑(r*4:ℕ)) (↑(s*4:ℕ)) (slide W P) (slide W Q)) ((↑((r+s)*4-3:ℕ):ℤ)*w 0) := by
  have hv : Bound w (y K+W) 0 := by
    apply ((bound_y K w).mono hy).add
    intro d hd
    rw [wt_pair,(ho.exponents hd).2,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hw.le
  rw [ho.source,h.source,slide,map_mul,map_mul,map_pow,subst_x,subst_y,subst_C]
  exact ((((bound_x K w).pow ((r+s)*4-3)).mul hv).C_mul _).mono (by rw [add_zero])

theorem Frame.corner (h : Frame k r s P Q J) (ho : Offset W 3) :
    idx 0 r ∈ (slide W P).support ∧ idx 0 s ∈ (slide W Q).support :=
  ⟨ho.vertex (height_bound h.highP) h.first, ho.vertex (height_bound h.highQ) h.second⟩

variable [CharZero K]

theorem Frame.transport (h : Frame k r s P Q J) (ho : Offset W 3)
    (hw : w 0 < 0) (ha : w 0*4 < w 1) (hy : w 1 ≤ 0)
    (hp : Level w (slide W P) r) :
    Level w (slide W Q) s ∧ (faceCol w ((r:ℤ)*w 1) (slide W P)).natDegree = r ∧
    RowRel r s (faceCol w ((r:ℤ)*w 1) (slide W P)) (faceCol w ((s:ℤ)*w 1) (slide W Q)) := by
  obtain ⟨hx,hz⟩ := h.corner ho
  have ht := top_of_mem hp hx (by simp [wt_pair])
  have hd : (faceCol w ((r:ℤ)*w 1) (slide W P)).natDegree = r := by
    have hle := ht.faceCol_order hw.ne hx (by simp [wt_pair])
    rw [idx_right] at hle
    obtain ⟨d,hm,_,he⟩ := ht.faceCol_term hw.ne
    have h₁ := height_bound (offset_high h.highP ho) d hm
    rw [wt_axis] at h₁
    omega
  have hr := h.family.left
  have hs := h.family.right
  have hl : (↑((r+s)*4-3:ℕ):ℤ)*w 0 < (r:ℤ)*w 1 + (↑(0:ℕ)*w 0+(s:ℤ)*w 1)-w 1 := by
    have h₁ := mul_lt_mul_of_pos_left ha (show 0 < (r:ℤ)+s-1 by omega)
    rw [show (↑((r+s)*4-3:ℕ):ℤ) = (r+s:ℤ)*4-3 by omega,Nat.cast_zero]
    linear_combination h₁ + hw
  have hh := transport_bound hw.ne (by decide) ha (by omega) hx hp hd hz
    (fun _ _ => Nat.zero_le _) (by push_cast; ring) (by push_cast; ring) (h.jbound ho hw hy) hl
  norm_num only [Nat.cast_zero,zero_mul,zero_add] at hh
  exact ⟨hh.1,hd,hh.2⟩

theorem Frame.fourth (h : Frame k r s P Q J) (ho : Offset W 3)
    (hp : Level (inward 4 1) (slide W P) r) : Level (inward 4 1) (slide W Q) s := by
  let b := (s:ℤ)+1
  have hb' : 0 < b := by unfold b; omega
  have hb : Level (inward (4*b-1) b) (slide W P) r := by
    intro d hd
    have h₁ := hp d hd
    have h₂ := height_bound (offset_high h.highP ho) d hd
    rw [wt_axis] at h₂
    rw [wt_inward,inward_one] at h₁ ⊢
    linear_combination b*h₁ + h₂
  have hq := (h.transport ho (by rw [inward_zero]; omega)
    (by rw [inward_zero,inward_one]; omega) (by rw [inward_one]; omega) hb).1
  intro d hd
  have h₁ := hq d hd
  rw [wt_inward,inward_one] at h₁ ⊢
  by_contra! hn
  have ht : (d 0:ℤ)+4*d 1+1 ≤ 4*s := by omega
  have h₂ := mul_le_mul_of_nonneg_left ht hb'.le
  have he : b ≤ (s:ℤ) := by linear_combination h₁ + h₂ + Int.natCast_nonneg (d 1)
  unfold b at he
  omega

variable [IsAlgClosed K]

theorem Frame.pure (h : Frame k r s P Q J) (ho : Offset W 3)
    (hw : w 0 < 0) (ha : w 0*4 < w 1) (hy : w 1 ≤ 0)
    (hp : Level w (slide W P) r) : ∃ z : K, PureRow w (slide W P) r z := by
  obtain ⟨hq,hd,he⟩ := h.transport ho hw ha hy hp
  obtain ⟨hx,hz⟩ := h.corner ho
  have htp := top_of_mem hp hx (by simp [wt_pair])
  have htq := top_of_mem hq hz (by simp [wt_pair])
  exact RowRel.pure (m := r) (n := s) he (by have := h.family.left; omega) (htp.faceCol_ne hw.ne)
    (htq.faceCol_ne hw.ne) hd h.family.cop

theorem Frame.peel (h : Frame k r s P Q J) (hn : n ≤ 4) :
    ∃ W : Plane K, Offset W 3 ∧ Level (inward n 1) (slide W P) r := by
  induction n with
  | zero =>
    refine ⟨0,.zero _,?_⟩
    simpa [Level,slide_zero] using bound_horizontal P
  | succ n ih =>
    obtain ⟨W,ho,hp⟩ := ih (by omega)
    obtain ⟨z,hz⟩ := h.pure ho (by simp) (by rw [inward_zero,inward_one]; omega)
      (by simp) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := n) (by simp)
    have ho' := ho.add_term (show n ≤ 3 by omega) z
    rw [← ho.compose] at hb hm
    refine ⟨_,ho',advance hb hm (by have := h.family.left; omega) (by simp) rfl (by simp; omega) ?_⟩
    intro u t hu ht h₁
    apply h.pure ho' _ _ _ h₁
    · simp [blend]; omega
    · simp only [blend,inward_zero,inward_one,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [blend,inward_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end J2.Direct
