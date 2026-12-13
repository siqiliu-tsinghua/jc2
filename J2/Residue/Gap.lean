module

public import J2.Residue.Passage

/-! # The two strict inequalities on a column with a given central order -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q R B : Plane K} {a : K}
  {m n k i N E F E' F' γ u : ℕ} {c : ℤ}

theorem scaled_table (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hn : border P ≠ 0) (hd : (border P).natDegree = m) (hm : 0 < m) (hg : 0 < γ) :
    ∃ (a : K) (R : Plane K), a ≠ 0 ∧ Table (C a*P) Q R m n γ := by
  let a := (border P).leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hb : Bound (dir 1 γ) (C a*P) (m*(γ:ℤ)) := hp.C_mul a
  have hu : MonicY (C a*P) m := by
    refine ⟨hb.axis_of_level (by omega),?_⟩
    rw [hb.slice_corner,map_mul,border_C,Polynomial.coeff_C_mul,← hd,
      Polynomial.coeff_natDegree,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hn),map_one]
  obtain ⟨R,t⟩ := table hu hm hg hb hq
  exact ⟨a,R,ha,t⟩

theorem Vanishes.unscale (h : Vanishes (C a*P) Q k N i) (ha : a ≠ 0) :
    Vanishes P Q k N i := by
  obtain ⟨B,R,hw,hb,hr⟩ := h
  obtain ⟨V,H,Z,T,⟨v,w,hc⟩,hp,hq⟩ := hw.data
  have hi : C (a⁻¹)*C a = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  refine ⟨B,C a*R,⟨hw.monic,hw.low.C_mul _,C a⁻¹*V,H,C a⁻¹*Z,T,?_,?_,?_⟩,hb,?_⟩
  · refine ⟨v,w*border (C a),?_⟩
    rw [map_mul,← mul_assoc, mul_assoc w,← map_mul,
      mul_comm (C a),hi,map_one,mul_one,hc]
  · have he := congrArg (C a⁻¹ * ·) hp
    rw [← mul_assoc,hi,one_mul] at he
    linear_combination he
  · rw [hq,show C a*R*(C a⁻¹*V) = C a⁻¹*C a*(R*V) by ring,hi,one_mul]
  · rw [entry_scale,hr,mul_zero]

theorem gap_at_zero [CharZero K] [IsAlgClosed K]
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hn : border P ≠ 0) (hd : (border P).natDegree = m)
    (hz : (border P).rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < m) (hg : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hb : ((γ:ℤ)-c)*m ≤ E') (hu : i+u+(m-1)*γ = n*γ) (ht : ((E':ℤ)+u-F')*m < E')
    (hl : c*↑(m-k:ℕ) ≤ E) (hw : ((E:ℤ)+i-F)*↑(m-k:ℕ) < E) (hi : i+2*E < N) :
    Vanishes P Q k N i := by
  obtain ⟨a,R,ha,t⟩ := scaled_table hp hq hn hd (by omega) hg
  have hs' : Source (C a*P) Q E F c := by
    obtain ⟨J,hj⟩ := hs
    refine ⟨a*J,?_⟩
    simpa only [mul_one,map_one,one_mul] using (localJac_scale E F P Q a 1).trans
      (by rw [hj,mul_one,← mul_assoc,← map_mul])
  have he' : (border (C a*P)).rootMultiplicity 0 = k := by
    rw [map_mul,border_C,Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hn),
      Polynomial.rootMultiplicity_C,zero_add,hz]
  have hr := t.gap (by omega) hs' hc he hf hb hu ht
  apply Vanishes.unscale (a := a) _ ha
  simpa [center] using (t.forward N).isolate he' hk hm hi hr hs' hl hw

end J2.Residue
