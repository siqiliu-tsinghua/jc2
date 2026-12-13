module

public import J2.Local.Slide

/-! # The first slope at a simple root is at least one -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.GD

variable {K : Type*} [Field K] {P Q : Plane K} {r s D l : ℕ} {J : K}
  {w : Weight} {u t : ℤ}

theorem inward_start (hp : Starts P r) : Top (inward 1 1) (face (-axis 0) 0 P) (-(r:ℤ)) := by
  apply top_of_mem _ (mem_face_iff.mpr ⟨hp.mem,by simp⟩) (by simp [wt_inward])
  intro m hm
  obtain ⟨hm',he⟩ := mem_face_iff.mp hm
  rw [wt_neg,wt_axis] at he
  have := hp.le hm' (by omega)
  rw [wt_inward]
  omega

theorem inward_degree (hp : Starts P r) (hw : w 0 < 0) (hy : w 1 < 0)
    (ht : Top w P (r*w 1)) :
    (faceCol w (r*w 1) P).natDegree = r := by
  have h₁ := ht.faceCol_order hw.ne hp.mem (by simp [wt_idx])
  rw [idx_right] at h₁
  obtain ⟨m,_,h₂,h₃⟩ := ht.faceCol_term hw.ne
  rw [wt_pair] at h₂
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (m 0)) hw.le
  have := le_of_mul_le_mul_right (by
    linear_combination -h₂ + h₄ : (m 1:ℤ)*(-w 1) ≤ r*(-w 1)) (neg_pos.mpr hy)
  omega

variable [CharZero K] [IsAlgClosed K]

theorem no_move (hp : Starts P r) (hq : Starts Q s) (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) (hd : 2 ≤ D) (hl : (r+s)*D = l+2)
    (hj : J ≠ 0) (he : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = C J*x K^l)
    (hw : w 0 < w 1) (hy : w 1 < 0) (hn : ¬ w 0 ∣ w 1)
    (ht : Top w P (r*w 1)) (hu : Top w Q (s*w 1)) :
    MonoRow w P r ∧ MonoRow w Q s := by
  have h₁ : 0 < w 1-w 0*D := by
    have := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ D by omega) (hw.trans hy).le
    omega
  have hh : (l:ℤ)*w 0 < r*w 1+s*w 1-w 1 := by
    have ha : ((r:ℤ)+s)*D = l+2 := by exact_mod_cast hl
    have hb := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ (r:ℤ)+s by omega) h₁.le
    have hD : w 0*(2*(D:ℤ)-3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    linear_combination hb + hD + hw - w 0*ha
  have hb := (top_C_X_pow w hj l).bound
  rw [← he] at hb
  have ha := ht.localRel hu hb hh
  rw [show (r:ℤ)*w 1-w 0*↑(r*D:ℕ) = (w 1-w 0*D)*r by push_cast; ring,
    show (s:ℤ)*w 1-w 0*↑(s*D:ℕ) = (w 1-w 0*D)*s by push_cast; ring] at ha
  have hrel := ha.cancel h₁.ne'
  have hx := (hw.trans hy).ne
  have hp' := ht.faceCol_ne hx
  have hq' := hu.faceCol_ne hx
  obtain ⟨z,hz⟩ := hrel.pure hr hp' hq' (inward_degree hp (hw.trans hy) hy ht) hc
  have hrel' : RowRel s r (faceCol w (s*w 1) Q) (faceCol w (r*w 1) P) := Eq.symm hrel
  obtain ⟨a,ha'⟩ := hrel'.pure hs hq' hp' (inward_degree hq (hw.trans hy) hy hu) hc.symm
  have hh₁ : PureCorner w P 0 r z := by simpa only [PureCorner,wt_idx,Nat.cast_zero,zero_mul,zero_add] using hz
  have hh₂ : PureCorner w Q 0 s a := by simpa only [PureCorner,wt_idx,Nat.cast_zero,zero_mul,zero_add] using ha'
  simpa only [MonoCorner,wt_idx,Nat.cast_zero,zero_mul,zero_add] using
    And.intro (hh₁.trivial hr hn hx) (hh₂.trivial hs hn hx)

theorem simple_root (hp : Starts P r) (hq : Starts Q s) (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) (hd : 2 ≤ D) (hl : (r+s)*D = l+2)
    (hj : J ≠ 0) (he : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = C J*x K^l) :
    Bound (inward 1 1) P (-(r:ℤ)) ∧ Bound (inward 1 1) Q (-(s:ℤ)) := by
  have h₁ := hp.horizontal
  have h₂ := hq.horizontal
  have h₃ := inward_start hp
  have h₄ := inward_start hq
  have hb : Bound (inward 1 1) (P*Q) (-(r:ℤ)+ -(s:ℤ)) := by
    by_contra hn
    obtain ⟨u,t,hu,ht,hb,v,hv,hl'⟩ :=
      (h₁.mul h₂).bound.next (h₁.refine_mul h₂ h₃ h₄).bound hn
    obtain ⟨h₅,h₆⟩ := h₁.upper_next h₂ h₃ h₄ hb
    let w := blend (-axis 0) (inward 1 1) u t
    have hw : w 0 < w 1 := by simp [w,blend,axis]; omega
    have hy : w 1 < 0 := by simp [w,blend,axis]; omega
    have ht' (n : ℕ) : u*0+t*(-(n:ℤ)) = n*w 1 := by simp [w,blend,axis]; ring
    rw [ht'] at h₅ h₆
    have hn' : ¬ w 0 ∣ w 1 := blend_not_dvd (by decide) (by decide) hu ht
    obtain ⟨hm,hn⟩ := no_move hp hq hr hs hc hd hl hj he hw hy hn' h₅ h₆
    have hh : u*(0+0)+t*(-(r:ℤ)+ -(s:ℤ)) = r*w 1+s*w 1 := by
      rw [← ht',← ht']; ring
    rw [hh,h₅.bound.face_mul h₆.bound] at hv
    have hlt := ((hm.top (inward 1 1)).mul (hn.top (inward 1 1))).bound v hv
    simp only [wt_inward,idx_left,idx_right,Nat.cast_zero,one_mul,zero_add] at hlt hl'
    exact hl'.not_ge hlt
  obtain ⟨i,hi⟩ := top_exists (inward 1 1) h₁.nonzero
  obtain ⟨j,hj'⟩ := top_exists (inward 1 1) h₂.nonzero
  have hi' := hi.bound _ hp.mem
  have hj'' := hj'.bound _ hq.mem
  simp only [wt_inward,idx_left,idx_right,Nat.cast_zero,one_mul,zero_add] at hi' hj''
  have := (hi.mul hj').le hb
  exact ⟨hi.bound.mono (by omega),hj'.bound.mono (by omega)⟩

end J2.GD
