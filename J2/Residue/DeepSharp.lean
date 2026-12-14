module

public import J2.Moment.Shear
public import J2.Residue.Shifts
public import J2.Residue.Equality
public import J2.Residue.ReadZoom

/-! # Lifting a sharp residue through an integral change of centre -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G : Plane K} {E F m n i k N : ℕ} {c : ℤ} {v : K}

/-- At equality a nonzero local value determines a common centre at
each integral order strictly below the terminal one. -/
theorem Value.raise (h : Value P Q m N i v) (hv : v ≠ 0) (hm : 0 < m)
    (hj : PowerSource P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (hl : k*m < E)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m))) :
    ∃ z : K, Bound (inward (↑(k+1:ℕ)) 1) (subst (x K) (shiftY k z) P)
      (-(↑(k+1:ℕ)*(m:ℤ))) := by
  let t := 1*i+k*(m-1)
  let M := t+2*(1*E-k*m)+1
  obtain ⟨B,R,hR,hB,hcR⟩ := h
  have hrN : k*m+M ≤ 1*N := by unfold M t; rw [Nat.mul_sub k, Nat.mul_one]; omega
  have h' := hR.zoom hm hB hk (by decide : 0 < 1) hw hrN
  have hr : entry (Residue.zoom k 1 R) t (m-1) ≠ 0 := by
    unfold t
    rw [entry_zoom _ (by decide),hcR]
    exact hv
  have hle : k*m ≤ 1*E := by omega
  have hj' := hj.change (by simpa using less_count hc hm) hle hw
  have hc' := shift_excess hc hle
  obtain ⟨z,l,U,W,ht,hm',_,hu,he,hw'⟩ := h'.pole hm (by unfold M; omega : t < M) hr
  have hcs := less_count hc' hm'
  have hjs := hj'.centered z
  have hN : t+2*(1*E-k*m) < M := by unfold M; omega
  have hwt := hu.power_weight ht he hN hw' hjs hcs
  have heq : ((↑(1*E-k*m:ℕ):ℤ)+↑t-↑(1*F:ℕ))*m = ↑(1*E-k*m:ℕ) := by
    unfold t
    rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,Nat.cast_mul]
    linear_combination hh
  have hpos : 0 < 1*E-k*m := by omega
  have htpos := pos_of_mul_pos_left (heq.symm ▸ Int.natCast_pos.mpr hpos) (Int.natCast_nonneg m)
  have heql : l = m := hm'.antisymm (Int.ofNat_le.mp
    (le_of_mul_le_mul_left (heq.le.trans hwt) htpos))
  cases heql
  exact ⟨z,Moment.ascend hw z (hu.power_sharp ht he hN hw' hjs hcs hpos heq)⟩

/-- Every order of vanishing in a test polynomial delays the first visible
coefficient by the same amount in a terminal integral chart. -/
theorem Value.terminal_weight (h : Value P (G*Q) m N i v)
    (hv : v ≠ 0) (hm : 0 < m) (hj : Source P Q E F c) (hc : c ≤ 0)
    (hi : i+2*E < N) (hk : 0 < k) (he : k*m = E)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m)))
    (hg : x K^n ∣ zoom k 1 G) : F+n ≤ i+k*(m-1) := by
  have hle : k*m ≤ 1*E := by omega
  have hq := hj.change (by omega) hle hw
  have hn : i+k*(m-1)+k*m < N := by rw [Nat.mul_sub,Nat.mul_one]; omega
  by_cases hn' : n ≤ i+k*(m-1)
  · obtain ⟨T,ht⟩ := hg
    have hv' := h.zoom_to (n := n) hm hk (by decide : 0 < 1) hw
      (show zoom k 1 (G*Q) = x K^n*(T*zoom k 1 Q) by rw [map_mul,ht,mul_assoc])
      (j := i+k*(m-1)-n) (by omega) (M := i+k*(m-1)-n+1) (by omega)
    obtain ⟨B,R,hR,hr⟩ := hv'
    have hb := hR.power_global hm (by omega) (hr.trans_ne hv) (hq.multiple T)
      ((mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans
        (Int.natCast_nonneg _))
    have ht : 0 ≤ (↑(1*E-k*m:ℕ):ℤ)+↑(i+k*(m-1)-n:ℕ)-↑(1*F:ℕ) :=
      nonneg_of_mul_nonneg_left ((Int.natCast_nonneg _).trans hb) (by positivity)
    omega
  have hd : x K^(i+k*(m-1)+1) ∣ zoom k 1 (G*Q) := by
    rw [map_mul]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans hg) _
  have := h.zoom_min hv hm hk (by decide : 0 < 1) hw hd (by omega)
  omega

end J2.Residue
