module

public import J2.Path.SideOrders
public import J2.Path.Negative
public import J2.Residue.Half

/-! # The orbit length of a mixed column at a finite point -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {M B r u v p q l : ℕ}

theorem Segment.column_orbits (h : Segment P r M B p q u v l) :
    let f := faceCol (mixed u v) (r*((u:ℤ)*B-v*M)) P
    ∃ T, Orbits f T v (r*q) ∧ T.natDegree = r*l := by
  let f := faceCol (mixed u v) (r*((u:ℤ)*B-v*M)) P
  have hx : mixed u v 0 ≠ 0 := by rw [mixed_zero]; exact neg_ne_zero.mpr h.vp.ne'
  have ht := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) hx h.top.ne
  have hd : f.natDegree = r*B := Nat.cast_injective (ht.unique h.height)
  have hs : GD.Supported v (r*B) f := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := profile_hit (i := 1) hi
    have he := (mem_face_iff.mp hm).2
    have hy := h.height.bound _ hm
    rw [wt_axis] at hy
    rw [wt_mixed,← mixed_scaled] at he
    have hx' := mul_le_mul_of_nonneg_left hy h.up.le
    have hu : m 0 ≤ r*M := by
      apply Int.ofNat_le.mp
      apply le_of_mul_le_mul_left _ h.vp
      omega
    obtain ⟨n,_,hn⟩ := primitive_step h.primitive h.up' he hu (by omega)
    exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨n,by omega⟩
  obtain ⟨T,hT⟩ := hs.orbits h.vp' (h.top.faceCol_ne hx)
  have he : (u:ℤ)*↑(r*q:ℕ)-v*↑(r*p:ℕ) = r*((u:ℤ)*B-v*M) := by
    rw [mixed_scaled,h.level]
  have hm := mixed_left_mem (homogeneous_face _ _ _) h.up h.bottom he
  have hy := profile_bottom (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) hx h.top.ne
  obtain ⟨d,hh,h₁⟩ := hy.realized
  have h₂ := hy.bound _ hm
  have h₃ := h.bottom.bound _ hh
  have h₄ := (mem_face_iff.mp hh).2
  simp only [wt_neg,wt_axis,wt_mixed,idx_right,neg_le_neg_iff,neg_inj] at h₁ h₂ h₃ h₄
  have ho : f.rootMultiplicity 0 = r*q := by
    change (d 1:ℤ) = f.natTrailingDegree at h₁
    change (f.natTrailingDegree:ℤ) ≤ ↑(r*q:ℕ) at h₂
    rw [row_order_zero]
    have h₅ := mul_le_mul_of_nonneg_left h₃ h.vp.le
    have h₆ : ↑(r*q:ℕ) ≤ (d 1:ℤ) := by
      apply le_of_mul_le_mul_left _ h.up
      omega
    omega
  rw [ho] at hT
  refine ⟨T,hT,?_⟩
  have hh' := hT.total
  rw [hd,h.rise,mul_add,mul_left_comm r v] at hh'
  exact Nat.mul_left_cancel h.vp' (by omega)

theorem Segment.five [CharZero K] [IsAlgClosed K] {s g : ℕ}
    (h : Segment P r 5 15 p q u v l)
    (hk : MinBad P Q) (hd : DegreeData P.totalDegree Q.totalDegree g r s) :
    (u = 1 ∧ v = 2 ∧ l = 5 ∧ p = 0 ∧ q = 5) ∨
    (u = 3 ∧ v = 8 ∧ l = 1 ∧ p = 2 ∧ q = 7) := by
  obtain ⟨_,hu,hw,_,_,hh⟩ := h.negative_data hk hd (by decide)
  have hp := h.pos
  have h₁ := h.up'
  have h₂ := h.width
  have h₃ := h.rise
  have h₄ := Nat.le_mul_of_pos_left l h₁
  have he : u*15-v*5 = 5 := by clear hh; omega
  rw [he] at hh
  have hc : ∀ u l : Fin 6, 0 < u.val → 0 < l.val → u.val*l.val ≤ 5 →
      (5 ∣ (15-(3*u.val-1)*l.val)-(5-u.val*l.val) ∨
        ∃ i ≤ l.val, 0 < i ∧ 5 ∣ ((3*u.val-1)-u.val)*i) →
      (u.val = 1 ∧ l.val = 5) ∨ (u.val = 3 ∧ l.val = 1) := by
    decide +kernel
  have hv : v = 3*u-1 := by clear hh; omega
  rcases hc ⟨u,by clear hh; omega⟩ ⟨l,by clear hh; omega⟩ h₁ hp (show u*l ≤ 5 by clear hh; omega) (by
        change (5 ∣ (15-(3*u-1)*l)-(5-u*l) ∨ ∃ i ≤ l, 0 < i ∧ 5 ∣ ((3*u-1)-u)*i)
        rw [← hv,show 15-v*l = q by clear hh; omega,show 5-u*l = p by clear hh; omega]
        exact hh) with ⟨h₅,h₆⟩|⟨h₅,h₆⟩ <;>
    clear hh <;> simp only at h₅ h₆ <;> subst u l <;> norm_num at h₂ h₃ <;> omega

end J2
