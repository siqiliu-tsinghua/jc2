module

public import J2.FoldPlane.Entries

/-! # The three equations in polynomial form after the six-row shift -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}

open FiveTable

theorem tab_atom (P : Plane K) (a d k m : ℕ) (z : K) :
    tab (C z*(x K^d*y K^a)*P) k m =
      if a ≤ k ∧ d ≤ m then z*tab P (k-a) (m-d) else 0 := by
  rw [tab,mul_assoc,entry_scale,entry_mul]
  simp only [entry_xy,ite_mul,one_mul,zero_mul]
  by_cases ht : a ≤ k ∧ d ≤ m
  · rw [ite_eq_left ht,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)),ite_eq_left (by simp)]
      rfl
      intro i _ hi
      simp [Ne.symm hi]
    intro j _ hj
    simp [Ne.symm hj]
  rw [ite_eq_right ht,Finset.sum_eq_zero,mul_zero]
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right]
  simp only [Finset.mem_range] at hi hj
  omega

theorem tab_diag (P : Plane K) (n k m : ℕ) : tab (diag K n*P) k m =
    if n ≤ k ∧ n ≤ m then tab P (k-n) (m-n) else 0 := by
  simpa only [map_one,one_mul,diag] using tab_atom P n n k m 1

theorem tab_pad (P : Plane K) (n k m : ℕ) (z : K) :
    tab (C z*y K^n*P) k m = if n ≤ k then z*tab P (k-n) m else 0 := by
  simpa only [pow_zero,one_mul,zero_le,and_true,Nat.sub_zero] using tab_atom P n 0 k m z

theorem tab_product {a b : ℕ} (hp : Lower a P) (hq : Lower b Q) (hu : tab U = read a P)
    (hv : tab V = read b Q) : tab (U*V) = read (a+b) (P*Q) := by
  funext k m
  rw [tab_mul,hu,hv,read_product hp hq]

theorem tab_defect (hp : Lower 32 P) (hq : Lower 48 Q) (hu : tab U = read 32 P)
    (hv : tab V = read 48 Q) : tab (defect U V) = read 96 (defect P Q) := by
  have he : tab (U^3) = read 96 (P^3) := by
    rw [pow_succ U 2,pow_succ P 2,sq,sq]
    exact tab_product (show Lower (32+32) (P*P) from hp.mul hp) hp (tab_product hp hp hu hu) hu
  have ht : tab (V^2) = read 96 (Q^2) := by
    rw [sq,sq]
    exact tab_product hq hq hv hv
  funext k m
  rw [defect,defect,tab,entry_sub,← tab,← tab,he,ht]
  unfold Fold.read
  split <;> simp [entry_sub]

structure Source (U V W : Plane K) (J : K) : Prop where
  uv : cross 8 12 U V = C J*(x K^6*y K^17)
  uw : cross 8 18 U W = 2*y K^11*V
  vw : cross 12 18 V W = 3*y K^11*U^2
  relation : defect U V = C J*(diag K 6*W)

theorem to_source {T : Plane K} (h : Companion P Q T b J)
    (he : T = C J⁻¹*defect P Q) (hu : tab U = read 32 P) (hv : tab V = read 48 Q)
    (hw : tab W = companion T) (hl : read 32 P 6 0 ≠ 0) [CharZero K] : Source U V W J := by
  have hh := h.triple hl
  rw [← hu,← hv,← hw] at hh
  constructor
  · apply tab_ext
    intro k m
    rw [tab_cross,hh.fg,tab,entry_monomial]
    exact if_congr ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩⟩ rfl rfl
  · apply tab_ext
    intro k m
    rw [tab_cross,hh.fd,← map_ofNat (C : K →+* Plane K),tab_pad]
  · apply tab_ext
    intro k m
    rw [tab_cross,hh.gd,← map_ofNat (C : K →+* Plane K),tab_pad,sq]
    simp only [tab_mul,FiveTable.square]
  have hz : read 32 P 0 0 ≠ 0 := by
    rw [(show At 32 0 0 0 32 by constructor <;> decide).read_eq,TwoTwentyFive.Full.base h.p]
    exact pow_ne_zero _ h.bn
  have hh' := corner (G := read 96 T) hz hl
    (fun i hi => by by_contra hh; have ht := of_read hh; unfold At at ht; omega)
    (fun i _ hi => off (v := 24) h.cap hi) h.zero h.fourth
    (fun i j ht => by rw [h.raw,ite_eq_right (by omega)])
  have h₁ : tab (diag K 6*W) = read 96 T := by
    funext k m
    rw [tab_diag,hw,companion,Fold.drop]
    split
    · rename_i hc
      rw [Nat.sub_add_cancel hc.1,Nat.sub_add_cancel hc.2]
    exact (hh' _ _ (by omega)).symm
  have h₂ : C J*T = defect P Q := by rw [he,← mul_assoc,← map_mul,mul_inv_cancel₀ h.jn,map_one,one_mul]
  apply tab_ext
  intro k m
  rw [tab_defect h.low h.high hu hv,tab,entry_scale,← tab,h₁,← read_scale,h₂]

end J2.FoldPlane
