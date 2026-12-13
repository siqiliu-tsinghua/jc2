module

public import J2.Moment.Three

/-! # Locating the origin of the reflected column from a surviving moment

The top row can vary with X. Its value at zero suffices. At the
limiting order the pole estimate recovers one full-multiplicity root.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q : Plane K} {m M E F i k : ℕ}
    {c : ℤ} {a : Polynomial K}

theorem Box.turn_top (h : Box P m M) (ht : (slice P M).eval 0 = 1) :
    (slice (turn m M P) m).eval 0 = 1 := by
  rw [slice_border,border_coeff]
  exact (h.read (Nat.zero_add _) (Nat.add_zero _)).trans (by
    rw [← slice_coeff,Polynomial.coeff_zero_eq_eval_zero]; exact ht)

theorem pure_border (hp : Bound (axis 1) P m) (ht : (slice P m).eval 0 = 1)
    (hk : 0 < k) (hw : Bound (inward k 1) P (-((k:ℤ)*m))) :
    border P = Polynomial.X^m := by
  ext j
  rw [Polynomial.coeff_X_pow]
  split
  next he => rw [he,← slice_border,ht]
  next he =>
    by_contra hn
    rw [border_coeff] at hn
    have h₁ := hp _ (mem_support_iff.mpr hn)
    have h₂ := hw _ (mem_support_iff.mpr hn)
    rw [wt_axis,idx_right] at h₁
    rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero,zero_add,neg_le_neg_iff] at h₂
    have := le_of_mul_le_mul_left h₂ (Int.natCast_pos.mpr hk)
    omega

theorem Mark.poly_unit (h : Mark P Q m a) (he : (slice P m).eval 0 = 1) :
    Poly P Q m a := by
  obtain ⟨L,hl,ht⟩ := h.data
  exact ⟨h.height,he,1,_,by simp,⟨hl,L,by simp⟩,by rw [one_mul,ht]⟩

variable [CharZero K] [IsAlgClosed K]

theorem Mark.detect (h : Mark P Q m a) (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (hi : a.coeff i ≠ 0) :
    ∃ (z : K) (l : ℕ), 0 < l ∧ l ≤ m ∧
      (border P).Monic ∧ (border P).natDegree = m ∧ (border P).rootMultiplicity z = l ∧
      (E:ℤ) ≤ ((E:ℤ)+i-F)*l := by
  obtain ⟨B,R,hR,hB,hcR⟩ := (h.poly_unit hp).jet hm (N := i+2*E+1) (by omega)
  obtain ⟨z,l,U,W,ht,hl,hz,hu,he,hw⟩ := hR.pole hm (by omega : i < i+2*E+1)
    ((hcR i (by omega)).trans_ne hi)
  exact ⟨z,l,ht,hl,hB ▸ hR.monic.border_monic,hB ▸ hR.monic.border_degree,hz,
    weight hu ht he (by omega) hw (hj.centered z) (less_count hc hl)⟩

theorem Mark.zero_unit (h : Mark P Q m a) (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Power P Q E F c) (hc : c*m ≤ E)
    (hh : ((E:ℤ)+i-F)*m < E) : a.coeff i = 0 := by
  by_contra hn
  obtain ⟨_,l,ht,hl,_,_,_,he⟩ := h.detect hm hp hj hc hn
  rcases le_total ((E:ℤ)+i-F) 0 with h₁|h₁
  · have := mul_nonpos_of_nonpos_of_nonneg h₁ (Int.natCast_nonneg l)
    have h₀ : E = 0 := by omega
    subst E
    have hs := neg_of_mul_neg_left hh (Int.natCast_nonneg m)
    have := mul_neg_of_neg_of_pos hs (Int.natCast_pos.mpr ht)
    omega
  exact not_le_of_gt hh (he.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) h₁))

theorem Mark.locate (h : Mark P Q m a) (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (hi : a.coeff i ≠ 0)
    (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (hl : k*m ≤ E) :
    ∃ G : Polynomial K, border (move G P) = Polynomial.X^m ∧
      Bound (inward k 1) (move G P) (-((k:ℤ)*m)) := by
  obtain ⟨z,l,_,hle,hf,hd,hz,he⟩ := h.detect hm hp hj hc hi
  have h₀ := (Nat.mul_pos hk hm).trans_le hl
  have ht := pos_of_mul_pos_left (hh.symm ▸ Int.natCast_pos.mpr h₀) (Int.natCast_nonneg m)
  have h₁ : l = m := hle.antisymm (Int.ofNat_le.mp (le_of_mul_le_mul_left (hh.le.trans he) ht))
  have hv := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    ((Polynomial.monic_X_sub_C z).pow m) hf
    (by simpa only [hz,h₁] using Polynomial.pow_rootMultiplicity_dvd (border P) z)
    (by rw [hd,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one])
  let D := -Polynomial.C z
  have hb : border (move D P) = Polynomial.X^m := by
    simp [move,D,border_subst,moveY,hv,Polynomial.pow_comp,Polynomial.sub_comp]
  obtain ⟨G,hG,hw⟩ := (h.shift hm D).translate hm hb (hj.moved D) hc hi hh hk hl
  have hcomp : move G (move D P) = move (G+D) P := by
    simp [move,D,moveY,subst_subst,sub_eq_add_neg,add_assoc,add_comm (-along G)]
  refine ⟨G+D,?_,hcomp ▸ hw⟩
  rw [← hcomp,border_move _ hG,hb]

end J2.Moment
