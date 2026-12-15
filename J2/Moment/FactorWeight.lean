module

public import J2.Residue.Unpad
public import J2.Residue.Weight

/-! # A numerator with a prescribed order after a change of variables -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G B R U : Plane K} {a b k E F i N L : ℕ} {c : ℤ}

omit [CharZero K] [IsAlgClosed K] in
theorem Piece.gain (h : Piece P (G*Q) B R k N) (hk : 0 < k)
    (he : border B = X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (ha : 0 < a) (hb : 0 < b) (hl : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hg : Residue.zoom a b G = x K^L*U) :
    ∃ j n T, b*i+a*(k-1) = j+L ∧ b*N-a*k = L+n ∧
      j+2*(b*E-a*k) < n ∧
      Piece (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (U*Residue.zoom a b Q)
        (reindex (inward a b) (-((a:ℤ)*k)) 1 B) T k n ∧ entry T j (k-1) ≠ 0 := by
  have hN := shift_precision hi hb hl
  have hx := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
  have hf := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
  rw [map_mul,hg,mul_assoc] at hf
  have hn : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by
    rw [entry_zoom _ hb]; exact hr
  have ha' : L ≤ b*i+a*(k-1) := by
    by_contra! hlt
    exact hn (hf.cancel (by omega) (dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _))
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le' ha'
  obtain ⟨n,hN'⟩ := Nat.exists_eq_add_of_le (show L ≤ b*N-a*k by omega)
  rw [hN'] at hf
  obtain ⟨T,hT,hpad⟩ := hf.unpad
  rw [hpad,hj',entry_pad] at hn
  exact ⟨j,n,T,hj',hN',by omega,hT,hn⟩

/-- A factor of the numerator may gain any prescribed power after the
change of variables. The estimate holds for all branches of the new face. -/
theorem Piece.factor_weight (h : Piece P (G*Q) B R k N) (hk : 0 < k)
    (he : border B = X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Source P Q E F c) (hc : c*k ≤ E)
    (ha : 0 < a) (hb : 0 < b) (hl : a*k ≤ b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hg : x K^L ∣ Residue.zoom a b G) :
    (b:ℤ)*E ≤ (b*((E:ℤ)+i-F)-L)*k := by
  obtain ⟨U,hu⟩ := hg
  obtain ⟨j,n,T,hj',_,hN,hT,hn⟩ := h.gain hk he hi hr ha hb hl hw hu
  obtain ⟨z,l,D,V,hl',hlk,_,hv,hd,hn'⟩ := hT.pole hk (by omega : j < n) hn
  have hg' := ((hj.change (by simpa using less_count hc hk) hl hw).multiple U).centered z
  have ht := hv.power_weight hl' hd hN hn' hg' (less_count (shift_excess hc hl) hlk)
  by_contra! hh
  apply (shrink_weight _ hl' hlk).not_ge ht
  have he' : (j:ℤ) = ↑(b*i+a*(k-1):ℕ)-L := eq_sub_of_add_eq (by exact_mod_cast hj'.symm)
  rw [he',Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
  linear_combination hh

end J2.Residue
