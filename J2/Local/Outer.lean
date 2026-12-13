module

public import J2.Univariate.Orders
public import J2.Local.Corrections

/-! # Transporting an upper bound to a second component

If the leftmost column of Q has degree F-i and abscissa i, a commuting
outer face of Q has to pass through that very corner. The proof reads
the degree from a univariate row relation.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
    {E F A B L : ℤ} {m n i : ℕ} {f : Polynomial K}

def faceCol (w : Weight) (d : ℤ) (P : Plane K) : Polynomial K := col (face w d P)

theorem Top.faceCol_ne (h : Top w P A) (hw : w 0 ≠ 0) : faceCol w A P ≠ 0 :=
  profile_ne (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) hw h.ne

theorem Top.faceCol_term (h : Top w P A) (hw : w 0 ≠ 0) :
    ∃ d ∈ P.support, wt w d = A ∧ d 1 = (faceCol w A P).natDegree := by
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1)
    (show (faceCol w A P).coeff (faceCol w A P).natDegree ≠ 0 from
      Polynomial.leadingCoeff_ne_zero.mpr (h.faceCol_ne hw))
  exact ⟨d,(mem_face_iff.mp hd).1,(mem_face_iff.mp hd).2,he⟩

theorem Top.faceCol_order (_h : Top w P A) (hw : w 0 ≠ 0)
    {d : Exponent} (hd : d ∈ P.support) (he : wt w d = A) :
    d 1 ≤ (faceCol w A P).natDegree :=
  Polynomial.le_natDegree_of_ne_zero (profile_mem (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) hw (mem_face_iff.mpr ⟨hd,he⟩))

theorem Layer.corner (h : Layer 0 1 E P A f) (he : E = (i:ℤ)+m)
    (ha : A = (m:ℤ)) (hd : f.natDegree = m) :
    idx i m ∈ P.support ∧ ∀ d ∈ P.support, i ≤ d 0 := by
  obtain ⟨d,ht,hw,hy⟩ := h.top.faceCol_term (by decide)
  rw [faceCol,h.row,hd] at hy
  rw [wt_inward,hy,one_mul,zero_mul,add_zero,one_mul] at hw
  refine ⟨?_,?_⟩
  · have h₁ : d 0 = i := by omega
    rw [← h₁,← hy,idx_eta]; exact ht
  · intro u hu
    have hh := h.top.bound u hu
    rw [wt_inward,one_mul,zero_mul,add_zero,one_mul] at hh
    omega

theorem Top.localRel (hp : Top w P A) (hq : Top w Q B)
    (hj : Bound w (localJac E F P Q) L) (hlt : L < A+B-w 1) :
    RowRel (A-w 0*E) (B-w 0*F) (faceCol w A P) (faceCol w B Q) := by
  have hw : inward (-(w 1)) (-(w 0)) = w := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> simp
  have hp' : Top (inward (-(w 1)) (-(w 0))) P A := hw.symm ▸ hp
  have hq' : Top (inward (-(w 1)) (-(w 0))) Q B := hw.symm ▸ hq
  have h := (layer_of_top hp' E).bracket (layer_of_top hq' F)
  rw [hw,show -w 0*E+A+(-w 0*F+B)+ -w 1- -w 0*(E+F) = A+B-w 1 by ring,
    hj.face_zero hlt,map_zero,mul_zero,sub_eq_zero,
    show -w 0*E+A = A-w 0*E by ring,show -w 0*F+B = B-w 0*F by ring] at h
  exact h

theorem Bound.faceCol_degree (hp : Bound w P (m*w 1)) (hx : idx 0 m ∈ P.support)
    (hw : 0 < w 0) (ha : 0 < w 1) :
    (faceCol w (m*w 1) P).natDegree = m := by
  have he : wt w (idx 0 m) = (m:ℤ)*w 1 := by simp [wt_pair]
  have ht := top_of_mem hp hx he
  have hle := ht.faceCol_order hw.ne' hx he
  rw [idx_right] at hle
  obtain ⟨d,_,hd,hy⟩ := ht.faceCol_term hw.ne'
  rw [wt_pair] at hd
  have hlo := mul_nonneg (Int.natCast_nonneg (d 0)) hw.le
  have h₁ : (d 1:ℤ) ≤ m := le_of_mul_le_mul_right (by omega) ha
  omega


theorem transport_bound [CharZero K] {D : ℤ} (hw : w 0 ≠ 0) (hD : 0 < D)
    (ha : w 0*D < w 1) (hm : 0 < m)
    (hx : idx 0 m ∈ P.support) (hp : Bound w P (m*w 1))
    (hd : (faceCol w (m*w 1) P).natDegree = m)
    (hy : idx i n ∈ Q.support) (hi : ∀ d ∈ Q.support, i ≤ d 0)
    (hem : E = D*m) (he : F = (i:ℤ)+D*n) (hj : Bound w (localJac E F P Q) L)
    (hlt : L < m*w 1 + (i*w 0+n*w 1) - w 1) :
    Bound w Q (i*w 0+n*w 1) ∧
    RowRel m n (faceCol w (m*w 1) P) (faceCol w (i*w 0+n*w 1) Q) := by
  have htp := top_of_mem hp hx (by simp [wt_pair])
  obtain ⟨B,hq⟩ := top_exists w (support_nonempty.mp ⟨_,hy⟩)
  have hb := hq.bound _ hy
  rw [wt_pair,idx_left,idx_right] at hb
  have hr := htp.localRel hq hj (by omega)
  have hA : (m:ℤ)*w 1-w 0*E = (w 1-w 0*D)*m := by rw [hem]; ring
  rw [hA] at hr
  have hm' : (0:ℤ) < m := by omega
  have ht := hr.degrees (mul_pos (sub_pos.mpr ha) hm') (htp.faceCol_ne hw)
    (hq.faceCol_ne hw) (by omega)
  obtain ⟨d,hmem,hwt,hdeg⟩ := hq.faceCol_term hw
  rw [wt_pair] at hwt
  rw [hd,← hdeg,mul_right_comm] at ht
  have he' := mul_right_cancel₀ hm'.ne' ht
  have hd' : (d 0:ℤ)+D*d 1 = F := by
    apply mul_left_cancel₀ hw
    linear_combination hwt - he'
  have hle : (i:ℤ) ≤ d 0 := Int.ofNat_le.mpr (hi d hmem)
  have hB : B = i*w 0+n*w 1 := by
    apply le_antisymm _ hb
    apply le_of_mul_le_mul_left _ hD
    linear_combination -D*hwt + w 1*hd' + w 1*he + mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr ha.le)
  rw [hB] at hq hr
  rw [show i*w 0+n*w 1-w 0*F = (w 1-w 0*D)*n by rw [he]; ring] at hr
  exact ⟨hq.bound,hr.cancel (sub_pos.mpr ha).ne'⟩

theorem outer_bound [CharZero K] (hw : 0 < w 0) (ha : w 0 < w 1) (hm : 0 < m)
    (hx : idx 0 m ∈ P.support) (hp : Bound w P (m*w 1))
    (hy : idx i n ∈ Q.support) (hi : ∀ d ∈ Q.support, i ≤ d 0)
    (he : F = (i:ℤ)+n) (hj : Bound w (localJac (m:ℤ) F P Q) L)
    (hlt : L < m*w 1 + (i*w 0+n*w 1) - w 1) :
    Bound w Q (i*w 0+n*w 1) ∧
    RowRel m n (faceCol w (m*w 1) P) (faceCol w (i*w 0+n*w 1) Q) :=
  transport_bound (D := 1) (E := m) hw.ne' (by decide) (by simpa using ha) hm hx hp
    (hp.faceCol_degree hx hw (hw.trans ha)) hy hi (by simp) (by simpa using he) hj hlt

end J2
