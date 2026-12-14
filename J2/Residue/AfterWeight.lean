module

public import J2.Residue.WeightedKill
public import J2.Residue.WeightedPole
public import J2.Poles.Leading
public import J2.Cover.Orbit

/-! # Killing the boundary coefficient one slope beyond a split -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q G W B R : Plane K} {E F k i j r M N : ℕ} {c : ℤ}

theorem align_root (f : Polynomial K) (k : ℕ) :
    ∃ t : K, ∀ z : K, f.natDegree = k → 0 < k → f.rootMultiplicity z = k → z = t := by
  by_cases h : ∃ t : K, f.rootMultiplicity t = k
  · obtain ⟨t,ht⟩ := h
    refine ⟨t,fun z hd hk hz => ?_⟩
    have hn := ne_zero_of_natDegree_gt (hk.trans_eq hd.symm)
    by_contra h'
    have := Cover.two_orders hn h'
    omega
  exact ⟨0,fun z _ _ hz => (h ⟨z,hz⟩).elim⟩

/-- After removing the first vanishing order of a multiplier, one can test
the remaining multiplier on the next face, including the equality case. -/
theorem Piece.after_weight [CharZero K] [IsAlgClosed K]
    (h : Piece P (G*Q) B R k N) (hk : 0 < k) (hb : border B = X^k)
    (hs : Source P Q E F c) (hc : c ≤ 0) (hle : k ≤ E)
    (hp : Bound (inward 1 1) P (-(k:ℤ)))
    (hw : Residue.zoom 1 1 G = x K^r*W) (hi : i+(k-1) = j+r) (hm : k+(r+M) ≤ N)
    (hj : j+2*(E-k) < M)
    (ht : E-k+j < F ∨ (E-k+j ≤ F+1 ∧ ∀ z : K,
      (initialCol P 1 1 k).rootMultiplicity z ≤ E-k ∧
      ((initialCol P 1 1 k).rootMultiplicity z = E-k → (border W).eval z = 0))) :
    entry R i (k-1) = 0 := by
  have hp' : Bound (inward 1 1) P (-((↑(1:ℕ):ℤ)*k)) := by simpa
  have hv := h.zoom hk hb (by decide : 0 < 1) (by decide : 0 < 1) hp'
    (l := r+M) (by simpa using hm)
  rw [map_mul,hw,mul_assoc] at hv
  obtain ⟨T,hT,he⟩ := hv.unpad
  have ht' := hs.change (by omega) (by simpa using hle : 1*k ≤ 1*E) hp'
  simp only [one_mul,Nat.cast_one] at ht' hT
  rw [← entry_zoom 1 (by decide : 0 < 1),he,one_mul,one_mul,hi,entry_pad]
  rcases ht with ht|⟨ht,hz⟩
  · by_contra hn
    have h₀ := hT.power_global hk hj hn (ht'.multiple W)
      ((mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans
        (Int.natCast_nonneg _))
    exact (mul_neg_of_neg_of_pos (by omega : (↑(E-k:ℕ):ℤ)+j-F < 0)
      (Int.natCast_pos.mpr hk)).not_ge ((Int.natCast_nonneg _).trans h₀)
  exact hT.kill_factor hk hj ⟨_,1,_,by decide,by rw [pow_one],(one_mul _).symm,ht'.single⟩
    (by omega) ht (by simpa only [initialCol,Nat.cast_one,one_mul] using hz)

end J2.Residue
