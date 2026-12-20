module

public import J2.Eightfold.MotherRows

/-! # Four successive divisions determine the degree-ten factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c d e t y z w δ m : K}
    {F L W U V D : K[X]}

def layer (k : K) (F L D : K[X]) :=
  (C k*derivative F*L-F*derivative L)*D-3*(F*L)*derivative D

theorem strip {k : K} {n : ℕ} (hk : k ≠ 0) (hf : F ≠ 0) (ha : a ≠ 0)
    (hc : clockOp F L W = C a) (hd : F^(n+1) ∣ layer k F L D) :
    ∃ E, D = F*E ∧ F^n ∣ layer (k-3) F L E := by
  have h : F ∣ D := by
    obtain ⟨B,hB⟩ := (dvd_pow_self F (show n+1 ≠ 0 by omega)).trans hd
    refine ⟨C (k*a)⁻¹*(13*B*W+(13-C k)*derivative L*D*W+
      39*L*derivative D*W-3*C k*L*derivative W*D),?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero hk ha))
    rw [← mul_assoc,mul_comm (C (k*a)) F,mul_assoc F,← mul_assoc (C (k*a)),
      ← map_mul,mul_inv_cancel₀ (mul_ne_zero hk ha),map_one,one_mul,map_mul]
    unfold clockOp at hc
    unfold layer at hB
    linear_combination 13*W*hB - C k*D*hc
  obtain ⟨E,rfl⟩ := h
  refine ⟨E,rfl,?_⟩
  rw [pow_succ',show layer k F L (F*E) = F*layer (k-3) F L E by
    simp only [layer,derivative_mul,map_sub,map_ofNat]; ring] at hd
  exact (mul_dvd_mul_iff_left hf).mp hd

theorem small_ne [CharP K 1789] {n : ℕ} (hn : 0 < n) (hi : n < 1789) : (n:K) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff K 1789]
  exact fun h => (not_le.mpr hi) (Nat.le_of_dvd hn h)

theorem determine [CharP K 1789] (hd : F.natDegree = 3) (ha : a ≠ 0)
    (hc : clockOp F L W = C a) (hw : W.natDegree ≤ 10) (hv : V.natDegree ≤ 11)
    (he : clockOp F L V = C (b*a)+F^4*D) : V = C b*W ∧ D = 0 := by
  have hf := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have h : F^(3+1) ∣ layer (13:K) F L (V-C b*W) := by
    refine ⟨D,?_⟩
    simp only [layer,map_ofNat,map_sub,derivative_mul,derivative_C,map_mul,clockOp] at he hc ⊢
    linear_combination he - C b * hc
  have hn (n : ℕ) (h : 0 < n ∧ n < 1789) : (n:K) ≠ 0 := small_ne h.1 h.2
  obtain ⟨E,hE,h⟩ := strip (by simpa using hn 13 (by decide)) hf ha hc h
  rw [show (13:K)-3 = 10 by ring] at h
  obtain ⟨G,hG,h⟩ := strip (n:=2) (by simpa using hn 10 (by decide)) hf ha hc h
  rw [show (10:K)-3 = 7 by ring] at h
  obtain ⟨H,hH,h⟩ := strip (n:=1) (by simpa using hn 7 (by decide)) hf ha hc h
  rw [show (7:K)-3 = 4 by ring] at h
  obtain ⟨I,hI,_⟩ := strip (n:=0) (by simpa using hn 4 (by decide)) hf ha hc h
  have h0 : V-C b*W = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (show F^4 ∣ V-C b*W from ⟨I,?_⟩)
    · have hi := natDegree_sub_le V (C b*W)
      have hj := natDegree_C_mul_le b W
      rw [natDegree_pow,hd]; omega
    rw [hE,hG,hH,hI]; ring
  have hz := sub_eq_zero.mp h0
  refine ⟨hz,?_⟩
  apply (mul_eq_zero.mp (show F^4*D = 0 from ?_)).resolve_left (pow_ne_zero 4 hf)
  rw [hz] at he
  simp only [clockOp,map_mul,derivative_mul,derivative_C] at he hc
  linear_combination C b * hc - he

end J2.ThreeEightyNine.Jet
