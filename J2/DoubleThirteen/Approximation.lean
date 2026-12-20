module

public import J2.DoubleThirteen.Difference

/-! # Ruling out a linear denominator for the first moments -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

private theorem cancel (hn : f ≠ 0) (h : (f*g).natDegree ≤ f.natDegree + k) :
    g.natDegree ≤ k := by
  by_cases he : g = 0
  · simp [he]
  rw [natDegree_mul hn he] at h
  omega

/-- Truncate the square root without adjoining Laurent series. -/
theorem truncated (hl : l ≤ 1) (hA : A.natDegree = 14+2*l) (hD : D.natDegree = 21+3*l)
    (hd : (D^2-A^3).natDegree = 10+6*l) (hw : (D-A*F).natDegree ≤ 9+2*l) :
    2*(D-A*F) = F*(A-F^2) ∧ (A-F^2).natDegree ≤ 2+l := by
  let W := D-A*F
  let L := A-F^2
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have hf : F ≠ 0 := by
    intro he
    simp only [he,mul_zero,sub_zero] at hw
    omega
  have hF : F.natDegree = 7+l := by
    have h := natDegree_sub_eq_left_of_natDegree_lt
      (by omega : (D-A*F).natDegree < D.natDegree)
    rw [sub_sub_cancel,natDegree_mul hn hf] at h
    omega
  have hs : (2*F*W-A*L).natDegree ≤ 4+2*l := by
    apply cancel hn
    rw [show A*(2*F*W-A*L) = (D^2-A^3)-W^2 by dsimp [L,W]; ring]
    have ht := natDegree_sub_le (D^2-A^3) (W^2)
    rw [natDegree_pow] at ht
    change W.natDegree ≤ _ at hw
    omega
  have hL : L.natDegree ≤ 2+l := by
    apply cancel hn
    rw [← sub_sub_cancel (2*F*W) (A*L)]
    have ht := natDegree_sub_le (2*F*W) (2*F*W-A*L)
    have h₁ := natDegree_mul_le (p := 2*F) (q := W)
    have h₂ : (2*F).natDegree ≤ F.natDegree := by
      simpa only [map_ofNat] using natDegree_C_mul_le (2:K) F
    change W.natDegree ≤ _ at hw
    omega
  refine ⟨?_,hL⟩
  by_contra he
  have ht := natDegree_add_le (2*F*W-A*L) (L^2)
  rw [show 2*F*W-A*L+L^2 = F*(2*W-F*L) by dsimp [L]; ring,
    natDegree_mul hf (sub_ne_zero.mpr he),natDegree_pow] at ht
  omega

variable [CharZero K]

theorem impossible (hl : l ≤ 1) (hA : A.natDegree = 14+2*l) (hD : D.natDegree = 21+3*l)
    (hd : (D^2-A^3).natDegree = 10+6*l) (hw : (D-A*F).natDegree ≤ 9+2*l)
    (hroot : l = 1 → ∃ v : K, A.eval v = 0 ∧ D.eval v = 0) : False := by
  obtain ⟨he,hs⟩ := truncated hl hA hD hd hw
  let L := A-F^2
  have ht : (3*A).natDegree = 14+2*l := by
    rw [← hA,← natDegree_C_mul (p := A) (by norm_num : (3:K) ≠ 0),map_ofNat]
  have hb : (3*A+L).natDegree = 14+2*l :=
    (natDegree_add_eq_left_of_natDegree_lt (by change L.natDegree ≤ _ at hs; omega)).trans ht
  have hi : -(C (4:K))*(D^2-A^3) = L^2*(3*A+L) := by
    rw [map_ofNat]
    dsimp [L]
    linear_combination (-2*D-3*A*F+F^3)*he
  have h₄ : (-(C (4:K))*(D^2-A^3)).natDegree = 10+6*l := by
    rw [neg_mul,natDegree_neg,natDegree_C_mul (by norm_num : (4:K) ≠ 0),hd]
  rw [hi] at h₄
  have hn : L ≠ 0 := by
    intro hn
    simp [hn] at h₄
    omega
  rw [natDegree_mul (pow_ne_zero _ hn)
    (ne_zero_of_natDegree_gt (by omega : 0 < (3*A+L).natDegree)),natDegree_pow,hb] at h₄
  obtain ⟨v,hv,hw⟩ := hroot (by omega)
  have hv' : F.eval v = 0 := by
    have h := congrArg (eval v) he
    simp [hv,hw] at h
    grind
  have hh : L.eval v = 0 := by simp [L,hv,hv']
  apply hn
  rw [eq_C_of_natDegree_eq_zero (by omega : L.natDegree = 0)] at hh ⊢
  rw [eval_C] at hh
  rw [hh,map_zero]

theorem no_approximation [IsAlgClosed K] (hf : f.natDegree = 14) (hg : g.natDegree = 21)
    (hs : (GD.theta 3 2 f g).natDegree = 3)
    (hl : L.natDegree ≤ 1) (hn : L ≠ 0) (hw : (L*g-f*F).natDegree ≤ 9) : False := by
  obtain ⟨a,ha,hd⟩ := normalize hf hg hs
  have h₁ : (C a*f).natDegree = 14 := by rw [natDegree_C_mul ha,hf]
  have h₂ : (C a*g).natDegree = 21 := by rw [natDegree_C_mul ha,hg]
  let A := L^2*(C a*f)
  let D := L^3*(C a*g)
  apply impossible (A := A) (D := D) (F := F) hl
  · dsimp [A]
    rw [natDegree_mul (pow_ne_zero _ hn)
      (ne_zero_of_natDegree_gt (by omega : 0 < (C a*f).natDegree)),natDegree_pow,h₁,add_comm]
  · dsimp [D]
    rw [natDegree_mul (pow_ne_zero _ hn)
      (ne_zero_of_natDegree_gt (by omega : 0 < (C a*g).natDegree)),natDegree_pow,h₂,add_comm]
  · rw [show D^2-A^3 = L^6*((C a*g)^2-(C a*f)^3) by dsimp [A,D]; ring,
      natDegree_mul (pow_ne_zero _ hn) (ne_zero_of_natDegree_gt
        (by omega : 0 < ((C a*g)^2-(C a*f)^3).natDegree)),natDegree_pow,hd,add_comm]
  · rw [show D-A*F = L^2*(C a*(L*g-f*F)) by dsimp [A,D]; ring]
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_C_mul ha]
    omega
  intro h
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root L (by
    rw [degree_eq_natDegree hn,h]
    exact_mod_cast (by decide : 1 ≠ (0:ℕ)))
  change L.eval v = 0 at hv
  exact ⟨v,by simp [A,hv],by simp [D,hv]⟩

end J2.DoubleThirteen
