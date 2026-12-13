module

public import J2.Poles.Column

/-!
# Splitting off the contribution at a prescribed root

The index i and the coefficient v of the reduced numerator are retained
even if other poles contribute to the same coefficient.
-/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V B R : Plane K} {z J : K}
  {r s D c γ k m n l i N : ℕ} {f : Polynomial K}

theorem Residue.Piece.at_root (h : Piece P Q B R (r*m) N) (hb : border B = f^r)
    (hf : f.Monic) (hd : f.natDegree = m) (hz : f.rootMultiplicity z = k)
    (hr : 0 < r) (hk : 0 < k) (hm : k < m) (hi : i < N) :
    ∃ (g : Polynomial K) (U V : Plane K) (v : K),
      g.Monic ∧ g.natDegree = m-k ∧ g.eval z ≠ 0 ∧ f = (X-C z)^k*g ∧
      Piece P Q U V (r*(m-k)) N ∧ border U = g^r ∧
      Value (center z P) (center z Q) (r*k) N i v ∧ entry R i (r*m-1) = v+entry V i (r*(m-k)-1) := by
  obtain ⟨g,hg,hgn⟩ := order_factor hf.ne_zero z
  rw [hz] at hg
  have h₁ := (monic_X_sub_C z).pow k
  have h₂ : g.Monic := h₁.of_mul_monic_left (hg ▸ hf)
  have hd' := congrArg natDegree hg
  rw [hd,natDegree_mul h₁.ne_zero h₂.ne_zero,natDegree_pow,natDegree_X_sub_C,mul_one] at hd'
  have hgd : g.natDegree = m-k := by omega
  have hm' : r*m = r*k+r*(m-k) := by rw [← mul_add,Nat.add_sub_of_le hm.le]
  have he : border B = (X-C z)^(r*k)*g^r := by
    rw [hb,hg,mul_pow,← pow_mul,mul_comm k]
  rw [hm'] at h
  have h₃ := Nat.mul_pos hr hk
  have h₄ := Nat.mul_pos hr (Nat.sub_pos_of_lt hm)
  obtain ⟨U,V,W,T,hU,hV,hb',hv,hs⟩ := h.split h₃ h₄
    ((monic_X_sub_C z).pow (r*k)) (by simp) (h₂.pow r) (by rw [natDegree_pow,hgd])
    he (coprime_linear hgn).pow hi
  refine ⟨g,V,T,entry W i (r*k-1),h₂,hgd,hgn,hg,hV,hv,⟨_,_,hU.shift z,?_,
    shift_entry hU.low h₃ z i⟩,by rw [hm',hs]⟩
  rw [border_center,hb',pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]

theorem Shifts.keep (h : Shifts r s c k P Q U V) {E F : ℤ}
    (hj : localJac E F P Q = MvPolynomial.C J*x K^n) :
    localJac E F U V = MvPolynomial.C J*x K^n := by
  induction h with
  | refl => exact hj
  | push _ _ _ _ _ ih =>
    rw [localJac_subst_y,ih]
    simp [shiftY,y]

namespace Poles.Data

variable (h : Data r s D c m γ P Q R f J)
include h

theorem source : Source P Q (r*D) (s*D) c := by
  refine ⟨J,?_⟩
  rw [← Nat.cast_add,← add_mul,← Nat.cast_sub h.bound,Int.toNat_natCast,h.equation]

theorem centered (z : K) :
    localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((r+s)*D-c) := by
  rw [center,localJac_subst_y,h.equation]
  simp [y]

theorem chart (hz : f.rootMultiplicity z = k) (hk : D < c*k) :
    Chart (center z P) (center z Q) r s D c k := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (X+C z)).rootMultiplicity 0 = k := by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← rootMultiplicity_eq_natTrailingDegree,hz]
  refine ⟨h.left,h.right,h.coprime,h.dp,hk,h.bound,Double.Column.starts ?_ hn he,
    Double.Column.starts ?_ hn he,J,h.jn,h.centered z⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]

theorem vanish [CharZero K] [IsAlgClosed K] {E F u : ℕ} (hm : 0 < r*m)
    (he : r*D+E = r*m*γ) (hf : s*D+F = s*m*γ)
    (hc : ((γ:ℤ)-c)*(r*m:ℕ) ≤ E) (hu : i+u+(r*m-1)*γ = s*m*γ)
    (ht : ((E:ℤ)+u-F)*(r*m:ℕ) < E) : entry R i (r*m-1) = 0 := by
  by_contra hr
  have hs := h.table.source h.source (by have := h.bound; rw [add_mul] at this; omega) he hf
  have h' := h.table.reverse_entry hu
  exact not_le_of_gt ht ((h.table.reverse (u+2*E+1)).global_weight hm (by omega : u+2*E < u+2*E+1)
    (h'.symm ▸ hr) hs hc)

end Poles.Data
end J2
