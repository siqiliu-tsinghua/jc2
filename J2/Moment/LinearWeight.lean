module

public import J2.Moment.Estimate
public import J2.Residue.Unpad

/-! # Inward gain for a numerator vanishing at the center -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q B R : Plane K}
    {m k a b E F i N : ℕ} {c : ℤ}

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_linear (h : Piece P (y K*Q) B R k N) (hk : 0 < k)
    (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (ha : 0 < a) (hb : 0 < b) (hl : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    ∃ j n T, b*i+a*(k-1) = j+a ∧ b*N-a*k = a+n ∧
      j+2*(b*E-a*k) < n ∧
      Piece (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (y K*zoom a b Q)
        (reindex (inward a b) (-((a:ℤ)*k)) 1 B) T k n ∧ entry T j (k-1) ≠ 0 := by
  have hN := shift_precision hi hb hl
  have hx := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
  have hg := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
  rw [map_mul,show zoom a b (y K) = x K^a*y K from subst_y _ _,mul_assoc] at hg
  have hn : entry (zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by
    rw [entry_zoom _ hb]; exact hr
  have ha' : a ≤ b*i+a*(k-1) := by
    by_contra! hlt
    exact hn (hg.cancel (by omega) (dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _))
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le' ha'
  obtain ⟨n,hN'⟩ := Nat.exists_eq_add_of_le (show a ≤ b*N-a*k by omega)
  rw [hN'] at hg
  obtain ⟨T,hT,hpad⟩ := hg.unpad
  rw [hpad,hj',entry_pad] at hn
  exact ⟨j,n,T,hj',hN',by omega,hT,hn⟩

/-- An extra factor of the centered coordinate contributes its entire
inward weight, even if the face has several different children. -/
theorem Ratio.linear_weight (h : Piece P (y K*Q) B R k N) (hk : 0 < k)
    (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Ratio P Q E F c) (hc : c*k ≤ E)
    (ha : 0 < a) (hb : 0 < b) (hl : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    (b:ℤ)*E ≤ (b*((E:ℤ)+i-F)-a)*k := by
  have hs := h.starts hk he (by omega)
  obtain ⟨j,n,T,hj',_,hN,hT,hn⟩ := zoom_linear h hk he hi hr ha hb hl hw
  obtain ⟨z,l,D,U,hl',hlk,_,hu,hd,hv⟩ := hT.pole hk (by omega : j < n) hn
  have hg' := ((hj.change hs hk hc hl hw).multiply (y K)).centered z
  have ht := Ratio.weight hu hl' hd hN hv hg' (less_count (shift_excess hc hl) hlk)
  by_contra! hh
  apply (shrink_weight _ hl' hlk).not_ge ht
  have he' : (j:ℤ) = ↑(b*i+a*(k-1):ℕ)-a := eq_sub_of_add_eq (by exact_mod_cast hj'.symm)
  rw [he',Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
  linear_combination hh

end J2.Moment
