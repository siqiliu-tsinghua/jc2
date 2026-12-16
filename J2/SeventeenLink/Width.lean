module

public import J2.SeventeenLink.Weight
public import J2.Coefficients.Cone
public import J2.Light.Pair

/-! # The width left by the exterior root of multiplicity twelve -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

private theorem edge_min {d : ℤ} (h : Bound (inward m 1) W d) (hn : border W ≠ 0) :
    -d ≤ (m:ℤ)*(border W).natTrailingDegree := by
  have hc := coeff_natTrailingDegree_ne_zero.mpr hn
  rw [border_coeff] at hc
  have hh := h _ (MvPolynomial.mem_support_iff.mpr hc)
  rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero] at hh
  omega

/-- A narrow strip between the two total degrees cannot accommodate the
orders at zero and one. Remove a factor of x until they fit. -/
theorem width (hf : f.eval 0 = 1) (h : Bound (dir 1 1) W (n:ℤ))
    (hl : Bound (inward 1 1) W (-(l:ℤ)))
    (ht : Bound (inward 4 1) (translateY f W) (-(m:ℤ)))
    (hk : 4*n+k ≤ m+4*l) : x K^k ∣ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨A,rfl⟩ := ih (by omega)
    have he : border A = 0 := by
      by_contra ha
      have h₀ := Bound.unpad_dir hl
      have h₁ := h.unpad_dir
      rw [translateY,map_mul,map_pow,subst_x] at ht
      have h₂ := Bound.unpad_dir ht
      have hn := leadingCoeff_ne_zero.mpr ha
      rw [← coeff_natDegree,border_coeff] at hn
      have hd := h₁ _ (MvPolynomial.mem_support_iff.mpr hn)
      rw [wt_dir,idx_left,idx_right] at hd
      have hc : border (translateY f A) = (border A).comp (X+C 1) := by
        simp [translateY,border_subst,border_along,hf]
      have hn' : border (translateY f A) ≠ 0 := by
        rw [hc]
        intro ht'
        have hh := congrArg (fun p : K[X] => p.comp (X-C 1)) ht'
        apply ha
        simpa [comp_assoc,add_comp] using hh
      have hL := edge_min (m := 1) h₀ ha
      have hH := edge_min (m := 4) h₂ hn'
      have ho := Cover.two_orders ha (zero_ne_one : (0:K) ≠ 1)
      rw [rootMultiplicity_eq_natTrailingDegree,rootMultiplicity_eq_natTrailingDegree] at ho
      unfold translateY at hc
      rw [hc] at hH
      simp only [map_zero,add_zero,comp_X] at ho
      norm_num at hd hL hH ho
      omega
    obtain ⟨B,rfl⟩ := x_dvd he
    exact ⟨B, by rw [pow_succ,mul_assoc]⟩

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 800000 in
theorem Gap.outer (h : Gap 27 1 21 27 3 U V P Q) (hw : (border U).rootMultiplicity 1 = 12) :
    ∃ f : K[X], f.eval 0 = 1 ∧ Bound (inward 4 1) (translateY f U) (-48) := by
  obtain ⟨J,hn,hj⟩ := h.equation
  have hs := row_center_starts h.nonzero hw
  have hh : localJac 54 81 (center 1 U) (center 1 V) =
      x K^(54+81-3)*MvPolynomial.C J := by
    rw [center,localJac_subst_y]
    change localJac 54 81 U V = MvPolynomial.C J*x K^(54+81-3) at hj
    rw [hj]; simp [y,mul_comm]
  obtain ⟨A,path,_,ha⟩ := GD.unit_until (E := 54) (F := 81) (c := 3)
    (L := 48) hs (by decide) (by decide) hh (by simpa using hn) (by decide) (by decide +kernel)
  obtain ⟨f,hf,rfl⟩ := Light.arc path
  refine ⟨f,hf,?_⟩
  intro d hd
  have := ha d hd
  rw [wt_inward] at this ⊢
  norm_num at this ⊢
  omega

end J2.SeventeenLink
