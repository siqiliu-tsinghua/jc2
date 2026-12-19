module

public import J2.ThreeEightyFour.TwelveContact
import J2.GD.Flux.Transport

/-! # The two light points must straddle the heavy point symmetrically -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {D : K[X]}

omit [IsAlgClosed K] [CharZero K] in
theorem three (ha : a ≠ z) (hb : b ≠ z) (hne : b ≠ a)
    (h : (X-C z)^i ∣ D) (h₁ : (X-C a)^j ∣ D) (h₂ : (X-C b)^j ∣ D) :
    (X-C z)^i * ((X-C a)^j * (X-C b)^j) ∣ D := by
  have hc : IsCoprime (X-C a) (X-C b) :=
    coprime_linear (by simp [sub_ne_zero.mpr hne.symm])
  have hd : IsCoprime (X-C z) ((X-C a)^j*(X-C b)^j) :=
    coprime_linear (by simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hb.symm])
  exact hd.pow_left.mul_dvd h (hc.pow.mul_dvd h₁ h₂)

omit [CharZero K] in
theorem outer_pair (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2) :
    ∃ w : K, w ≠ 0 ∧ w ≠ z ∧ f.rootMultiplicity w = 2 ∧
      f = (X-C z)^12*((X-C 0)^2*(X-C w)^2) := by
  classical
  have hz' : z ≠ 0 := by rintro rfl;omega
  have hz₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have h₁ := (GD.root_mem h.monic.ne_zero).mpr (show 0 < f.rootMultiplicity 0 by omega)
  have h₂ := Finset.mem_erase.mpr ⟨hz'.symm,h₁⟩
  let S := (f.roots.toFinset.erase z).erase 0
  have hsum : ∑ t ∈ S, f.rootMultiplicity t = 2 := by
    have hu := Finset.add_sum_erase _ f.rootMultiplicity hz₁
    have hv := Finset.add_sum_erase _ f.rootMultiplicity h₂
    rw [GD.degree_sum,h.degree,hz] at hu
    unfold S
    omega
  obtain ⟨t,ht,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ t ∈ S, f.rootMultiplicity t ≠ 0 by omega)
  obtain ⟨ht₀,ht'⟩ := Finset.mem_erase.mp ht
  obtain ⟨htz,htm⟩ := Finset.mem_erase.mp ht'
  have ht₁ := (GD.root_mem h.monic.ne_zero).mp htm
  have ht₂ := Finset.single_le_sum (f := f.rootMultiplicity) (fun _ _ => Nat.zero_le _) ht
  have ht₃ : f.rootMultiplicity t = 2 := by
    have := h.index.dvd (by omega) t
    omega
  refine ⟨t,ht₀,htz,ht₃,?_⟩
  have he := three (D := f) (i := 12) (j := 2) hz'.symm htz ht₀
    (hz ▸ pow_rootMultiplicity_dvd f z) (h₀ ▸ pow_rootMultiplicity_dvd f 0)
    (ht₃ ▸ pow_rootMultiplicity_dvd f t)
  have hm := ((monic_X_sub_C z).pow 12).mul
    (((monic_X_sub_C (0:K)).pow 2).mul ((monic_X_sub_C t).pow 2))
  apply eq_of_monic_of_dvd_of_natDegree_le hm h.monic he
  rw [h.degree,natDegree_mul ((monic_X_sub_C z).pow 12).ne_zero
    (((monic_X_sub_C (0:K)).pow 2).mul ((monic_X_sub_C t).pow 2)).ne_zero,
    natDegree_mul ((monic_X_sub_C (0:K)).pow 2).ne_zero ((monic_X_sub_C t).pow 2).ne_zero]
  simp

omit [IsAlgClosed K] [CharZero K] in
theorem read_parent (h : zoom 1 1 P = x K^24*U)
    (he : i+j = 24+n) : (coeffX P i).coeff j = (coeffX U n).coeff j := by
  have hr := entry_zoom 1 (by decide : 0 < 1) P i j
  rw [one_mul,one_mul,he,h,← coeffX_coeff,coeffX_pad,← coeffX_coeff] at hr
  exact hr.symm

omit [IsAlgClosed K] in
private theorem middle (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ((X^24*((X-C a)^4*(X-C b)^4):K[X])).coeff 25 = 0) : b = -a := by
  have he := coeff_X_pow_mul ((X-C a)^4*(X-C b)^4) 24 1
  have hr : (derivative ((X-C a)^4*(X-C b)^4)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    norm_num at he ⊢
    rwa [← he]
  simp [derivative_mul,derivative_pow,map_ofNat] at hr
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:K) ≠ 0 by norm_num)
    (pow_ne_zero 3 ha)) (pow_ne_zero 3 hb))
  linear_combination -hr

theorem midpoint (h : Exterior 2 3 16 7 16 56 1 P Q f J)
    (hz : f.rootMultiplicity z = 12) (h₀ : f.rootMultiplicity 0 = 2)
    (hp : zoom 1 1 (center z P) = x K^24*U) (ho : coeffX U 1 = 0) :
    f.rootMultiplicity (z+z) = 2 ∧
    border (center z P) = X^24*((X-C z)^4*(X-C (-z))^4) := by
  obtain ⟨w,_,hne,hm,hf⟩ := outer_pair h hz h₀
  have he : border (center z P) = X^24*((X-C (-z))^4*(X-C (w-z))^4) := by
    rw [border_center,h.first,hf,pow_comp,mul_comp,mul_comp,pow_comp,pow_comp,pow_comp,
      sub_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp,C_comp,map_zero,sub_zero,add_sub_cancel_right,
      map_sub,map_neg,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    ring
  have hc := read_parent hp (i := 0) (j := 25) (n := 1) rfl
  rw [coeffX_zero,he,ho,coeff_zero] at hc
  have hh := middle (neg_ne_zero.mpr (show z ≠ 0 by rintro rfl;omega)) (sub_ne_zero.mpr hne) hc
  rw [neg_neg] at hh
  rw [hh,mul_comm ((X-C (-z))^4)] at he
  exact ⟨by rw [← sub_eq_iff_eq_add.mp hh,hm],he⟩

end J2.ThreeEightyFour.Twelve
