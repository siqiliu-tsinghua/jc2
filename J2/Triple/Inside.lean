module

public import J2.Triple.Reverse
public import J2.Local.Offset

/-! # The four inner translations on the reversed table -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple

variable {K : Type*} [Field K] {P Q W : Plane K} {J : K} {m n : ℕ} {w : Weight}

theorem height_bound (hp : Level (dir 1 5) P m) : Bound (axis 1) P m := by
  intro d hd
  have ht := hp d hd
  rw [wt_dir,dir_one] at ht
  rw [wt_axis]; omega

theorem offset_high (hp : Level (dir 1 5) P m) (ho : Offset W 3) :
    Level (dir 1 5) (slide W P) m :=
  hp.subst (bound_x _ _) (ho.bound (by decide) (by decide))

theorem Frame.jbound (h : Frame P Q J) (ho : Offset W 3) (hw : w 0 < 0) (hy : w 1 ≤ 0) :
    Bound w (localJac 12 16 (slide W P) (slide W Q)) (25*w 0) := by
  have hv : Bound w (y K+W) 0 := by
    apply ((bound_y K w).mono hy).add
    intro d hd
    rw [wt_pair,(ho.exponents hd).2,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hw.le
  rw [ho.source,h.source,slide,map_mul,map_mul,map_pow,subst_x,subst_y,subst_C]
  exact ((((bound_x K w).pow 25).mul hv).C_mul _).mono (by norm_num)

theorem Frame.corner (h : Frame P Q J) (ho : Offset W 3) :
    idx 0 3 ∈ (slide W P).support ∧ idx 0 4 ∈ (slide W Q).support :=
  ⟨ho.vertex (height_bound h.highP) h.first, ho.vertex (height_bound h.highQ) h.second⟩

variable [CharZero K]

theorem Frame.transport (h : Frame P Q J) (ho : Offset W 3)
    (hw : w 0 < 0) (ha : w 0*4 < w 1) (hy : w 1 ≤ 0)
    (hp : Level w (slide W P) 3) :
    Level w (slide W Q) 4 ∧ (faceCol w (3*w 1) (slide W P)).natDegree = 3 ∧
    RowRel 3 4 (faceCol w (3*w 1) (slide W P)) (faceCol w (4*w 1) (slide W Q)) := by
  obtain ⟨hx,hz⟩ := h.corner ho
  have ht := top_of_mem hp hx (by simp [wt_pair])
  have hd : (faceCol w (↑(3:ℕ)*w 1) (slide W P)).natDegree = 3 := by
    have hle := ht.faceCol_order hw.ne hx (by simp [wt_pair])
    rw [idx_right] at hle
    obtain ⟨d,hm,_,he⟩ := ht.faceCol_term hw.ne
    have h₁ := height_bound (offset_high h.highP ho) d hm
    rw [wt_axis] at h₁
    omega
  have hh := transport_bound hw.ne (by decide) ha (by decide) hx hp hd hz
    (fun _ _ => Nat.zero_le _) (by decide) (by decide) (h.jbound ho hw hy)
    (by norm_num; omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,zero_add] at hh hd
  exact ⟨hh.1,hd,hh.2⟩

theorem Frame.fourth (h : Frame P Q J) (ho : Offset W 3)
    (hp : Level (inward 4 1) (slide W P) 3) : Level (inward 4 1) (slide W Q) 4 := by
  have hb : Level (inward 19 5) (slide W P) 3 := by
    intro d hd
    have h₁ := hp d hd
    have h₂ := height_bound (offset_high h.highP ho) d hd
    rw [wt_axis] at h₂
    rw [wt_inward,inward_one] at h₁ ⊢
    omega
  have hq := (h.transport ho (by decide) (by decide) (by decide) hb).1
  intro d hd
  have h₁ := hq d hd
  rw [wt_inward,inward_one] at h₁ ⊢
  omega

variable [IsAlgClosed K]

theorem Frame.pure (h : Frame P Q J) (ho : Offset W 3)
    (hw : w 0 < 0) (ha : w 0*4 < w 1) (hy : w 1 ≤ 0)
    (hp : Level w (slide W P) 3) : ∃ z : K, PureRow w (slide W P) 3 z := by
  obtain ⟨hq,hd,he⟩ := h.transport ho hw ha hy hp
  obtain ⟨hx,hz⟩ := h.corner ho
  have htp := top_of_mem hp hx (by simp [wt_pair])
  have htq := top_of_mem hq hz (by simp [wt_pair])
  exact RowRel.pure (m := 3) (n := 4) he (by decide) (htp.faceCol_ne hw.ne)
    (htq.faceCol_ne hw.ne) hd (by decide)

theorem Frame.peel (h : Frame P Q J) (hn : n ≤ 4) :
    ∃ W : Plane K, Offset W 3 ∧ Level (inward n 1) (slide W P) 3 := by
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
    refine ⟨_,ho',advance hb hm (by decide) (by simp) rfl (by simp; omega) ?_⟩
    intro u t hu ht h₁
    apply h.pure ho' _ _ _ h₁
    · simp [blend]; omega
    · simp only [blend,inward_zero,inward_one,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [blend,inward_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end J2.Triple
