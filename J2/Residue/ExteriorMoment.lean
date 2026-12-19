module

public import J2.Residue.TiltedMoment

/-! # Coordinates of a nonzero moment on an exterior edge -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q R S : Plane K}
    {m n γ j p u i : ℕ}

theorem Table.exterior_moment (ht : Table P Q R m n γ)
    (h : Table P (y K^j*Q) S m (j+n) γ)
    (hp : 0 < p) (hb : Level (dir p 1) P m) (he : u+1 = p*γ)
    (hr : entry S i (m-1) ≠ 0) :
    ∃ d l : ℕ, i+d+(m-1)*γ = (j+n)*γ ∧ l+u*j = p*d+u*(m-1) ∧
      ∀ N : ℕ, ∃ W : Plane K, Piece (reindex (dir p 1) m 1 P)
        (y K^j*zoom u p (invert γ n Q)) (reindex (dir p 1) m 1 P) W m N ∧
        entry W l (m-1) ≠ 0 := by
  have hh := h.numerator _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hh
  obtain ⟨d,hd⟩ : ∃ d : ℕ, i+d+(m-1)*γ = (j+n)*γ :=
    ⟨(j+n)*γ-(m-1)*γ-i,by omega⟩
  have hu : u*j ≤ p*d+u*(m-1) := by
    by_contra! hl
    have hw := h.tilt (b := p) (a := 1) (by simpa using hb) he (u*j)
    rw [ht.invert_moment,map_mul,map_pow,show zoom u p (y K) = x K^u*y K from subst_y _ _,
      mul_pow,← pow_mul,mul_assoc] at hw
    have hz := hw.cancel hl ((pow_dvd_pow _ hl).trans (dvd_mul_right _ _))
    rw [entry_zoom u hp,h.reverse_entry hd] at hz
    exact hr hz
  obtain ⟨l,hl⟩ : ∃ l : ℕ, l+u*j = p*d+u*(m-1) :=
    ⟨p*d+u*(m-1)-u*j,Nat.sub_add_cancel hu⟩
  exact ⟨d,l,hd,hl,ht.tilt_moment h hp hb he hr hd hl⟩

end J2.Residue
