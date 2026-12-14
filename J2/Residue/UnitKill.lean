module

public import J2.Residue.RationalSharp
public import J2.Residue.Unpad
public import J2.HundredEight.FourTerminal

/-! # Vanishing after one integral change of slope -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G R W B : Plane K} {k N i d l E F : ℕ} {c : ℤ}

theorem Piece.unit_kill (h : Piece P (G*Q) B R k N) (hk : 0 < k)
    (hb : border B = Polynomial.X^k) (hj : RationalSource P Q E F c)
    (hc : c ≤ 0) (hle : k ≤ E)
    (hp : Bound (inward 1 1) P (-(k:ℤ))) (hg : Residue.zoom 1 1 G = x K^d*W)
    (hi : l+d = i+(k-1)) (hn : i+2*E < N)
    (ht : E-k+l < F ∨ (E-k+l ≤ F+1 ∧
      ∀ z : K, (border (reindex (inward 1 1) (-(k:ℤ)) 1 P)).rootMultiplicity z ≤ E-k ∧
        ((border (reindex (inward 1 1) (-(k:ℤ)) 1 P)).rootMultiplicity z = E-k →
          (border W).eval z = 0))) : entry R i (k-1) = 0 := by
  have hp' : Bound (inward (1:ℕ) (1:ℕ)) P (-((↑(1:ℕ):ℤ)*k)) := by simpa
  have hw := h.zoom hk hb (by decide : 0 < 1) (by decide : 0 < 1) hp'
    (show 1*k+(d+(l+2*(E-k)+1)) ≤ 1*N by omega)
  have hc' : c*k ≤ E := (mul_nonpos_of_nonpos_of_nonneg hc (Int.natCast_nonneg _)).trans
    (Int.natCast_nonneg _)
  have hj' := hj.change (h.starts hk hb (by omega)) hk hc' (by omega) hp'
  simp only [one_mul,Nat.cast_one] at hw hj'
  rw [map_mul,hg,mul_assoc] at hw
  obtain ⟨T,hw',he⟩ := hw.unpad
  have hu : entry T l (k-1) = entry R i (k-1) := by
    rw [← entry_pad T l (k-1) d,← he,hi]
    simpa using entry_zoom 1 (by decide : 0 < 1) R i (k-1)
  rw [← hu]
  rcases ht with ht|⟨ht,hv⟩
  · by_contra hh
    have h₀ := hw'.rational_global hk (Nat.lt_succ_self _) hh (hj'.multiply W)
      ((mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _))
    exact (mul_neg_of_neg_of_pos (by omega : (↑(E-k:ℕ):ℤ)+l-F < 0)
      (Int.natCast_pos.mpr hk)).not_ge ((Int.natCast_nonneg _).trans h₀)
  exact hw'.kill_factor hk (Nat.lt_succ_self _) hj' (by omega) ht hv

end J2.Residue
