module

public import J2.Residue.Unpad
public import J2.Residue.PowerEquality

/-! # Transport of polynomial moments at exterior integral slopes -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q B R S : Plane K}
    {E F m n k γ j p u d i l N : ℕ} {c : ℤ}

/-- At the last step over the zero root the moment contributes its full
power of the parameter in addition to the regular numerator. -/
theorem Piece.zero_moment [CharZero K] (h : Piece P (y K^j*Q) B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*k < N)
    (hs : Source P Q k F c) (hc : c ≤ 0)
    (hp : Bound (inward 1 1) P (-(k:ℤ))) (hl : i+k ≤ F+j) :
    entry R i (k-1) = 0 := by
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-(↑(1:ℕ)*(k:ℤ))) := by simpa using hp
  have hu := h.zoom hk he (by decide : 0 < 1) (by decide : 0 < 1) hb
    (show 1*k+(i+k) ≤ 1*N by omega)
  have hv := hs.change (by omega) le_rfl hb
  simp only [tsub_self,one_mul,Nat.cast_one] at hv hu
  have hd := hv.single.regular (by omega) (hu.degree hk (by omega))
  have hq : x K^(F+j) ∣ Residue.zoom 1 1 (y K^j*Q) := by
    rw [map_mul,map_pow,show Residue.zoom 1 1 (y K) = x K^1*y K from subst_y _ _,pow_one,
      mul_pow,pow_add,mul_comm (x K^j*y K^j)]
    exact mul_dvd_mul hd (dvd_mul_right _ _)
  have hh := hu.cancel (show 1*i+1*(k-1) < i+k by omega)
    ((pow_dvd_pow _ (by omega : 1*i+1*(k-1)+1 ≤ F+j)).trans hq)
  rwa [entry_zoom 1 (by decide : 0 < 1)] at hh

theorem Table.invert_moment (ht : Table P Q R m n γ) (j : ℕ) :
    invert γ (j+n) (y K^j*Q) = y K^j*invert γ n Q := by
  have hy : reindex (dir 1 γ) (dir 1 γ 1) 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair,monomial_pair]
  have hv : Bound (dir 1 γ) (y K) γ := bound_y K _
  rw [dir_one] at hy
  unfold invert
  rw [Nat.cast_add,add_mul,(hv.pow j).reindex_mul ht.second,hv.reindex_pow,hy]

theorem Table.tilt_moment (ht : Table P Q R m n γ)
    (h : Table P (y K^j*Q) S m (j+n) γ)
    (hp : 0 < p) (hb : Level (dir p 1) P m) (he : u+1 = p*γ)
    (hr : entry S i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = (j+n)*γ)
    (hl : l+u*j = p*d+u*(m-1)) (N : ℕ) :
    ∃ W : Plane K, Piece (reindex (dir p 1) m 1 P) (y K^j*zoom u p (invert γ n Q))
        (reindex (dir p 1) m 1 P) W m N ∧ entry W l (m-1) ≠ 0 := by
  have hw := h.tilt (b := p) (a := 1) (by simpa using hb) he (u*j+N)
  rw [ht.invert_moment,map_mul,map_pow,show zoom u p (y K) = x K^u*y K from subst_y _ _,
    mul_pow,← pow_mul,mul_assoc,Nat.cast_one,mul_one] at hw
  obtain ⟨W,hW,hW'⟩ := hw.unpad
  refine ⟨W,hW,?_⟩
  rw [← entry_pad W l (m-1) (u*j),← hW',hl,entry_zoom u hp,h.reverse_entry hd]
  exact hr

/-- A moment below the height ratio vanishes when the only possible
large pole is the one at zero and its order is already accounted for. -/
theorem Piece.small_moment [CharZero K] [IsAlgClosed K] {D t : ℕ}
    (h : Piece P (y K^j*Q) B R m N) (hm : 0 < m) (hl : l+2*D < N)
    (hs : Source P Q D F c) (hc : c ≤ 0)
    (hp : Bound (inward 1 1) P (-(D:ℤ)))
    (hr : p = t ∨ (border P).rootMultiplicity 0 = D ∧
      ∀ z : K, z ≠ 0 → (border P).rootMultiplicity z ≤ E)
    (hE : 0 < E) (he : D + p*E = t*E) (hj : j+1 < t)
    (ha : 0 < p) (hb : l+D+p ≤ F+j+1) :
    entry R l (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,U,W,hk,_,hz,hW,hU,hn'⟩ := h.pole hm (by omega : l < N) hn
  have hle : (D:ℤ) ≤ ((D:ℤ)+l-F)*k := hW.power_weight hk hU hl hn'
    ((hs.multiple (y K^j)).centered z) ((mul_nonpos_of_nonpos_of_nonneg hc
      (Int.natCast_nonneg _)).trans (by omega))
  have hpos : F ≤ D+l := by
    by_contra! hlt
    exact (mul_neg_of_neg_of_pos (by omega : (D:ℤ)+l-F < 0) (Int.natCast_pos.mpr hk)).not_ge
      ((Int.natCast_nonneg D).trans hle)
  obtain ⟨hzero,hrest⟩ := hr.resolve_left (by omega)
  by_cases hzne : z = 0
  · subst z
    have he' := hzero.symm.trans hz
    clear hz
    subst k
    simp only [center,map_zero,add_zero,subst_id] at hW
    exact hn' (hW.zero_moment hk hU hl hs hc hp (by omega))
  have h₁ : D ≤ (j+1-p)*E := by
    rw [← Nat.cast_le (α := ℤ),Nat.cast_mul]
    exact hle.trans (mul_le_mul (by omega) (Int.ofNat_le.mpr (hz ▸ hrest z hzne))
      (Int.natCast_nonneg k) (Int.natCast_nonneg _))
  have h₂ := Nat.mul_lt_mul_of_pos_right hj hE
  have h₃ := Nat.mul_le_mul_right E (show p ≤ j+1 by omega)
  rw [Nat.sub_mul] at h₁
  omega

end J2.Residue
