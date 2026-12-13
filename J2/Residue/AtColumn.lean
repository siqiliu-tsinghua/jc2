module

public import J2.Residue.Compare
public import J2.Poles.Translate

/-! # Local expansions at primitive crossing edges with v = 1 -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R : Plane K} {r s g M B u D c k e N : ℕ} {z : K} {A : Polynomial K}

/-- Normalize a direct column while retaining the actual output scalars.
The same column can be used for a local slope argument or a residue expansion. -/
theorem Branch.monic_column (h : Branch P Q H z g r s M B u 1 D c k) :
    let U := centerFace (mixed u 1) (↑(r*D:ℕ)) 1 (z^u) P
    let V := centerFace (mixed u 1) (↑(s*D:ℕ)) 1 (z^u) Q
    ∃ (b d : K) (f : Polynomial K) (J : K), b ≠ 0 ∧ d ≠ 0 ∧
      f.Monic ∧ f.natDegree = B ∧ f.rootMultiplicity 0 = k ∧
      border (C b*U) = f^r ∧ border (C d*V) = f^s ∧ J ≠ 0 ∧
      localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (C b*U) (C d*V) = C J*x K^((r+s)*D-c) := by
  let U := centerFace (mixed u 1) (↑(r*D:ℕ)) 1 (z^u) P
  let V := centerFace (mixed u 1) (↑(s*D:ℕ)) 1 (z^u) Q
  let F := movedCol H (z^u)
  obtain ⟨p,q,hn,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.col_chart.equation
  obtain ⟨hF,hd,ht,_⟩ := h.moved
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv hf hg
  let a := F.leadingCoeff⁻¹
  let b := a^r/p
  let d := a^s/q
  let f := F*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF)
  have h₀ : f.Monic := Polynomial.monic_mul_leadingCoeff_inv hF
  have h₁ : f.natDegree = B := by
    dsimp only [f]; rw [Polynomial.natDegree_mul_C ha]; exact hd
  have h₂ : f.rootMultiplicity 0 = k := by
    dsimp only [f]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hF (Polynomial.C_ne_zero.mpr ha)),
      Polynomial.rootMultiplicity_C,add_zero]
    exact ht
  have h₃ : border (C b*U) = f^r := by
    rw [map_mul,border_C,show border U = Polynomial.C p*F^r from centerFace_border hu hf _,
      ← mul_assoc,← map_mul,show b*p = a^r from div_mul_cancel₀ _ hn,map_pow,mul_comm]
    exact (mul_pow F _ _).symm
  have h₄ : border (C d*V) = f^s := by
    rw [map_mul,border_C,show border V = Polynomial.C q*F^s from centerFace_border hv hg _,
      ← mul_assoc,← map_mul,show d*q = a^s from div_mul_cancel₀ _ hq,map_pow,mul_comm]
    exact (mul_pow F _ _).symm
  have hb : b ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hn
  have hd' : d ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hq
  refine ⟨b,d,f,b*d*J,hb,hd',h₀,h₁,h₂,h₃,h₄,mul_ne_zero (mul_ne_zero hb hd') hJ,?_⟩
  rw [localJac_scale]
  rw [hj,← mul_assoc,← map_mul]

theorem Branch.expansion (h : Branch P Q H z g r s M B u 1 D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : s*D+u = r*D+e)
    (hN : 0 < N) (hR : Fraction P Q (r*B) A R) :
    ∃ (U V T W : Plane K) (f : Polynomial K) (J : K),
      f.Monic ∧ f.natDegree = B ∧ f.rootMultiplicity 0 = k ∧
      border U = f^r ∧ border V = f^s ∧ J ≠ 0 ∧
      localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) U V = C J*x K^((r+s)*D-c) ∧
      Piece U V T W (r*B) N ∧ border T = border U ∧
      Expansion (slice R (r*B-1)) (A*slice P (r*B)) (slice W (r*B-1)) e N := by
  let U := centerFace (mixed u 1) (↑(r*D:ℕ)) 1 (z^u) P
  let V := centerFace (mixed u 1) (↑(s*D:ℕ)) 1 (z^u) Q
  obtain ⟨b,d,f,J,hb,hd',h₀,h₁,h₂,h₃,h₄,hJ,hj⟩ := h.monic_column
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv
  have hh : (slice (C b*U) (r*B)).eval 0 = 1 := by
    have ht' : (f^r).natDegree = r*B := by rw [Polynomial.natDegree_pow,h₁]
    rw [slice_border,h₃,← ht',Polynomial.coeff_natDegree,(h₀.pow r).leadingCoeff]
  obtain ⟨T,W,hT,hW,hw⟩ := hR.column hp hm (hp.bound.center_y _ _ _ _)
    (hu.undo_center b (z^u)) (hv.undo_center d (z^u)) hb hd' he hh hN
  exact ⟨_,_,T,W,f,J,h₀,h₁,h₂,h₃,h₄,hJ,hj,hT,hW,hw⟩

end J2
