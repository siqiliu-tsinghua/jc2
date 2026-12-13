module

public import J2.Local.Blocks

/-! # Transferring a sharp diagonal support bound to the other component -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K}
  {E F : ℤ} {m d p : ℕ}

theorem Guides.confine (h : Guides P E Q F F) (hE : 0 < E) (hF : 0 < F)
    (hp : Top (dir 1 1) P m) (he : E+d = m) (hd : 0 < d) (hp' : 0 < p)
    (hr : (faceCol (dir 1 1) m P).rootMultiplicity 0 = p*d) (hQ : Q ≠ 0)
    (hb : Bound (dropWeight p) P (p*E)) :
    Bound (dropWeight p) Q (p*F) := by
  let t := F*d+F+1
  let v := blend (dir 1 1) (dropWeight p) 1 t
  have ht : 0 < t := by unfold t; positivity
  have hx : v 0 = 1+t*p := by simp [v,blend,dropWeight]
  have hy : 0 < v 1 := by
    simp only [v,blend,dir_one,one_mul,dropWeight]
    have := mul_nonneg ht.le (show (0:ℤ) ≤ (p:ℤ)-1 by omega)
    omega
  have hv : Top v P (1*m+t*(p*E)) := by
    apply (hp.drop_face he hr).to_blend
    intro x h₀
    rw [wt_blend]
    exact add_le_add (by simpa using hp.bound x h₀) (mul_le_mul_of_nonneg_left (hb x h₀) ht.le)
  obtain ⟨b,hq⟩ := top_exists v hQ
  have he' : 1*(m:ℤ)+t*(p*E)-v 0*E = d := by rw [hx,← he]; ring
  have heq := h hy (sub_pos.mp (he'.symm ▸ Int.natCast_pos.mpr hd)) hv hq
  rw [he'] at heq
  intro x h₀
  by_contra! hlt
  have hi := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) ht.le
  have hu := hq.bound x h₀
  rw [show v = _ from rfl,wt_blend] at hu
  have hn : 0 ≤ wt (dir 1 1) x := by rw [wt_dir]; positivity
  have hl : t-F ≤ b-v 0*F := by rw [hx]; linear_combination hi+hu+hn
  have := mul_le_mul_of_nonneg_right (show 1 ≤ E by omega) (le_trans (by unfold t; nlinarith : (0:ℤ) ≤ t-F) hl)
  rw [heq,one_mul] at this
  unfold t at hl
  omega

theorem Blocks.both [CharZero K] [IsAlgClosed K] (h : Blocks P E d)
    (g : Guides P E Q F F) (hE : 0 < E) (hF : 0 < F)
    (hp : Top (dir 1 1) P m) (he : E+d = m) (hd : 0 < d) (hp' : 0 < p)
    (hr : (faceCol (dir 1 1) m P).rootMultiplicity 0 = p*d) (hQ : Q ≠ 0) :
    Bound (dropWeight p) P (p*E) ∧ Bound (dropWeight p) Q (p*F) :=
  let hb := h.confine hp he hd hp' hr
  ⟨hb,g.confine hE hF hp he hd hp' hr hQ hb⟩

end J2
