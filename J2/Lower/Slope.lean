module

public import J2.Lower.Diagonal

/-! # Slopes below a vertex on or above the diagonal -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {r s p q g : ℕ} {u v : ℤ}

theorem Rising.steep (h : Rising P r p q u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) (hp : p ≤ q) : u < v := by
  have hd := h.up.trans_le (hk.mixed_lower data h.up h.top.bound)
  have hr : (0:ℤ) < r := Nat.cast_pos.mpr data.left_pos
  have ha := mul_pos hr hd
  by_contra! hle
  rcases hle.eq_or_lt with he|hlt
  · subst v
    have hw (m : Exponent) : wt (mixed u u) m = u * wt (mixed 1 1) m := by
      rw [wt_mixed,wt_mixed]
      ring
    have he : r*(u*q-u*p) = u*(r*((q:ℤ)-p)) := by ring
    rw [he] at ha
    exact hk.keller.no_diagonal (h.top.rescale h.up hw he)
      (pos_of_mul_pos_right ha h.up.le) ((rescale_face h.up.ne' hw he P) ▸ h.wide)
  have hx := hk.keller.aux h.top ha (by rw [mixed_zero,mixed_one]; omega)
  obtain ⟨_,j,hj,_,he⟩ := mixed_endpoint h.vp hlt (homogeneous_face _ _ _) ha h.wide h.height hx
  have h₁ : (u-v)*q ≤ u*q-v*p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (p:ℤ) ≤ q by omega) h.vp.le]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
  have h₃ := mul_lt_mul_of_pos_left (show (1:ℤ) < j by omega) ha
  rw [Nat.cast_mul] at he
  nlinarith only [h₂,h₃,he]

theorem Rising.gap (h : Rising P r p q u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) (hp : p ≤ q) :
    p+1 < q := by
  obtain ⟨_,_,hlt,_,_,_⟩ := h.lower hk data
  have hs := h.steep hk data hp
  have h₁ := hk.mixed_lower data h.up h.top.bound
  by_contra! hz
  nlinarith only [h₁,mul_lt_mul_of_pos_right hs (by omega : (0:ℤ) < p),
    mul_le_mul_of_nonneg_left (show (q:ℤ) ≤ p+1 by omega) h.up.le]

theorem OneTwenty.six {H : Plane K} {z : K}
    (h : Branch P Q H z 40 2 3 30 10 4 1 10 3 6) : False := by
  obtain ⟨p,q,_,_,he,hl⟩ := h.crossing.lower h.minimal h.degrees
  obtain ⟨m,hm,hn⟩ := h.crossing.start
  have h₁ := hl.bound _ hm
  have h₂ := (mem_face_iff.mp hm).2
  rw [wt_neg,wt_axis] at h₁
  rw [wt_mixed] at h₂
  have he' := he
  norm_num at he' h₁ h₂
  obtain ⟨_,_,hp⟩ := h.crossing.prev h.minimal (by omega : 0 < p) (by decide) he hl
  have := hp.gap h.minimal h.degrees (by omega)
  omega

end J2
