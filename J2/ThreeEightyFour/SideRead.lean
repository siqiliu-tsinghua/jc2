module

public import J2.ThreeEightyFour.SideDet
import J2.Residue.FirstIndex
import J2.Residue.Select
import J2.Residue.Prepare
import J2.Residue.Mirror

/-! # Passing the first three moments from height 64 to height eight -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.SideMinor
open Polynomial Residue Poles Minors Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B U V H T R : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {a b α β J D z : K} {j i : ℕ}

theorem local_value (h : Face 2 3 64 4 32 P Q f J) (hz : f.rootMultiplicity 0 = 28)
    (hl : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 4)
    (t : Minors.Table P Q B 64 600 1 M) (hb : border B = border P)
    (hj : j ≤ 2) (hi : i < 80) : Value P (y K^j*Q) 56 600 i ((M j).coeff i) := by
  obtain ⟨R,hR,hM⟩ := t j hj
  have h₀ : (border B).rootMultiplicity 0 = 56 := by
    rw [hb,h.first,order_pow h.monic.ne_zero,hz]
  have hh := hR.select_power h₀ (by decide) (by decide) (i := i) (by omega)
    (h.source.multiple (y K^j)) (by
      intro x hx _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have hm := hl x hx
      have hh : ((128:ℤ)+↑i-192)*(2*(f.rootMultiplicity x:ℤ)) < 128 := by
        have h₁ : (128:ℤ)+↑i-192 ≤ 15 := by omega
        have h₂ : 0 ≤ 2*(f.rootMultiplicity x:ℤ) := by positivity
        have := mul_le_mul_of_nonneg_right h₁ h₂
        omega
      constructor
      · omega
      simpa using hh)
  rw [← hM,slice_coeff]
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh

omit [CharZero K] [IsAlgClosed K] in
theorem read_value (hj : j ≤ 2)
    (hp : Bound (inward 2 1) P (-112)) (hq : Bound (inward 2 1) Q (-168))
    (hx : ∀ i < 80, Value P (y K^j*Q) 56 600 i (f.coeff i))
    (he : MvPolynomial.C a*focus 2 1 56 P = U) (he' : MvPolynomial.C b*focus 2 1 84 Q = V)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : (border U).Monic) (hd : (border U).natDegree = 56)
    (t : Minors.Table U V B 56 100 1 L) (hB : border B = border U) :
    X^(58+2*j+18) ∣ f-X^(58+2*j)*(C (b/a)⁻¹*L j) := by
  have hz : zoom 2 1 (y K^j*Q) =
      x K^(2*j+168)*(y K^j*focus 2 1 84 Q) := by
    rw [map_mul,map_pow,show zoom 2 1 (y K) = x K^2*y K from subst_y _ _,
      zoom_eq (m := 168) hq,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm]
    rfl
  refine congr_at (div_ne_zero hb ha) ?_ ?_
  · intro i hi
    by_contra hn
    have := (hx i (by omega)).zoom_min hn (by decide) (by decide : 0 < 2) (by decide : 0 < 1)
      hp (show x K^(2*j+168) ∣ _ from ⟨_,hz⟩) (by omega)
    omega
  intro i hi
  have hv := (hx (i+(58+2*j)) (by omega)).zoom_to (by decide) (by decide : 0 < 2)
    (by decide : 0 < 1) hp hz (j := i) (M := 100) (by omega) (by omega)
  have hs := hv.scale ha b
  rw [he,mul_left_comm (MvPolynomial.C b),he'] at hs
  obtain ⟨D,W,hW,hw⟩ := hs
  obtain ⟨R,hR,hM⟩ := t j hj
  have hd' := hW.border_of_degree (by decide) hm hd one_ne_zero (by rw [map_one,one_mul])
  have hh := x_dvd_entry (hR.unique hW (hB.trans hd'.symm)) (show i < 100 by omega) 55
  rw [← hM,slice_coeff,← hw]
  rwa [entry_sub,sub_eq_zero] at hh

theorem first (h : Face 2 3 64 4 32 P Q f J) (hz : f.rootMultiplicity 0 = 28)
    (hl : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 4)
    (t : Minors.Table P Q B 64 600 1 M) (hb' : border B = border P)
    (hp : Bound (inward 2 1) P (-112)) (hq : Bound (inward 2 1) Q (-168))
    (he : MvPolynomial.C a*focus 2 1 56 P = U) (he' : MvPolynomial.C b*focus 2 1 84 Q = V)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : Face 2 3 8 2 28 U V g D)
    (hm : TwentyThree.Marked 28 (center z U) (center z V) (g.comp (X+C z)) D) :
    X^137 ∣ (principal M 2).det ∧ (principal M 2).det.coeff 137 ≠ 0 := by
  have h₁ : (border U).Monic := by rw [hf.first]; exact hf.monic.pow _
  have h₂ : (border U).natDegree = 56 := by rw [hf.first,natDegree_pow,hf.degree]
  obtain ⟨A,L,u,hu⟩ := RationalMinors.prepare_table h₁ h₂ (by decide) (by decide : 0 < 100) V 1
  obtain ⟨hx,hy⟩ := ExtraTwentyThree.visible hm u hu
  apply shift_det (inv_ne_zero (div_ne_zero hb ha)) _ hx hy
  intro j hj
  exact read_value hj hp hq (fun _ hi => local_value h hz hl t hb' hj hi)
    he he' ha hb h₁ h₂ u hu

end J2.ThreeEightyFour.SideMinor
