module

public import J2.TwoFortyFive.Normalized

/-! # Factoring the unique mother supported on three double roots and the origin -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial Residue

open Triple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {a b c J : K}
    {P Q R : Plane K} {f : Polynomial K}

theorem three (h : Input P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (ha : f.rootMultiplicity a = 2) (hb : f.rootMultiplicity b = 2)
    (hc : f.rootMultiplicity c = 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 2) : False := by
  have h₀ : 0 ≠ a := by rintro rfl; omega
  have h₁ : 0 ≠ b := by rintro rfl; omega
  have h₂ : 0 ≠ c := by rintro rfl; omega
  have hm : (triple a b c).Monic :=
    (monic_X_sub_C a).mul ((monic_X_sub_C b).mul (monic_X_sub_C c))
  have hd : (triple a b c).natDegree = 3 := by
    rw [triple,(monic_X_sub_C _).natDegree_mul ((monic_X_sub_C _).mul (monic_X_sub_C _)),
      (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
    simp only [natDegree_X_sub_C]
  have h₃ : X*triple a b c^2 ∣ f := by
    have hu := coprime_linear (z := 0) (v := triple a b c^2)
      (by simp [triple,h₀.symm,h₁.symm,h₂.symm])
    rw [map_zero,sub_zero] at hu
    have hr := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
    apply hu.mul_dvd (by simpa using dvd_iff_isRoot.mpr hr)
    have hv := coprime_linear (z := a) (v := (X-C b)*(X-C c))
      (by simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hac])
    have hw := coprime_linear (z := b) (v := X-C c) (by simp [sub_ne_zero.mpr hbc])
    rw [triple,mul_pow]
    apply hv.pow.mul_dvd ((le_rootMultiplicity_iff h.monic.ne_zero).mp ha.ge)
    rw [mul_pow]
    exact hw.pow.mul_dvd ((le_rootMultiplicity_iff h.monic.ne_zero).mp hb.ge)
      ((le_rootMultiplicity_iff h.monic.ne_zero).mp hc.ge)
  have hf : f = triple a b c^2*X := by
    rw [mul_comm]
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_X.mul (hm.pow 2)) h.monic h₃
    rw [h.degree,monic_X.natDegree_mul (hm.pow 2),natDegree_X,natDegree_pow,hd]
  have hv (z : K) : (X : Polynomial K).rootMultiplicity z ≤ 1 := by
    simpa using order_le_degree (X : Polynomial K) z
  have hl : ∀ z : K, z ∉ [a,b,c] → f.rootMultiplicity z ≤ 1 := by
    intro z hs
    simp at hs
    rw [hf,rootMultiplicity_mul ((hm.pow 2).mul monic_X).ne_zero,rootMultiplicity_eq_zero
      (by simp [IsRoot,triple,sub_ne_zero.mpr hs.1,sub_ne_zero.mpr hs.2.1,
        sub_ne_zero.mpr hs.2.2]),zero_add]
    exact hv z
  obtain ⟨w,hw,hw'⟩ := collect h hz (xs := [a,b,c]) (by simp [hab,hac,hbc,h₀,h₁,h₂])
    (by simp [ha,hb,hc]) hl
  obtain ⟨S,hs⟩ := h.clock
  obtain ⟨G,dg,hg⟩ := reduce hs hm monic_X hd (by simp) (n := 2) rfl hf ho hv
  exact Triple.incompatible hf h.jn dg hg (hw' a (by simp)) (hw' b (by simp)) (hw' c (by simp))
    (by simpa [add_assoc] using hw)

end J2.TwoFortyFive
