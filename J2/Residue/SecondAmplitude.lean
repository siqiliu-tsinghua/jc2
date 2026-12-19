module

public import J2.Residue.NextAmplitude

/-! # The second residue coefficient with moving numerator and denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R V : Plane K} {m N : ℕ} {v : K}


theorem Amplitude.multiply {A U D : K[X]} (h : Amplitude A U v) (hd : D ≠ 0) :
    Amplitude (D*A) (D*U) v := by
  obtain ⟨R,hr,he,hR⟩ := h
  have ha : A ≠ 0 := by rintro rfl; simp at hr
  refine ⟨D*R,?_,?_,?_⟩
  · rw [natDegree_mul hd ha]
    exact natDegree_mul_le.trans_lt (by omega)
  · rw [natDegree_mul hd ha,leadingCoeff_mul,show D.natDegree+A.natDegree-1 =
      D.natDegree+(A.natDegree-1) by omega,coeff_mul_add_eq_of_natDegree_le le_rfl
      (show R.natDegree ≤ A.natDegree-1 by omega),coeff_natDegree,he]
    ring
  rw [← mul_sub]
  exact mul_dvd_mul (dvd_refl _) hR

def secondNumerator (A B a b D E : K[X]) :=
  A*(A*E-D*B)-a*(A*b-a*B)

private theorem two_product (P Q : Plane K) :
    coeffX (P*Q) 2 = border P*coeffX Q 2+coeffX P 1*coeffX Q 1+coeffX P 2*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

theorem second_remainder (h : MonicY B m) (hm : 0 < m)
    (hr : Low R m) (hv : (border V).natDegree = 0)
    (hn : border V ≠ 0) (he : entry R 2 (m-1) = v) :
    Amplitude ((border B*border V)^3) (border V^3*secondNumerator
      (border B) (border R) (coeffX B 1) (coeffX R 1) (coeffX B 2) (coeffX R 2)) v := by
  have ht : Bound (axis 1) R (↑(m-1:ℕ)) := by
    rw [Nat.cast_sub hm,Nat.cast_one]; exact hr
  have h₁ := ht.horizontal_degree 0
  rw [coeffX_zero] at h₁
  have h₂ := ht.horizontal_degree 1
  have h₃ := upper_below h hm (by decide : 0 < 1)
  obtain ⟨ht₁,ht₂⟩ := varied_remainder h hm (by decide : 0 < 2) hr hv he
  have hu := h.border_degree
  have hl : Amplitude ((border B*border V)^2)
      (border V^2*(border B*coeffX R 2-coeffX B 2*border R)) v := by
    refine ⟨_,?_,?_,by rw [sub_self]; exact dvd_zero _⟩
    · rw [natDegree_pow,natDegree_mul h.border_ne hn,hv,add_zero,hu]; exact ht₁
    rw [natDegree_pow,natDegree_mul h.border_ne hn,hv,add_zero,hu,leadingCoeff_pow]; exact ht₂
  have hs : Amplitude ((border B*border V)^3)
      (border V^3*coeffX B 1*(border B*coeffX R 1-coeffX B 1*border R)) 0 := by
    apply Amplitude.small
    rw [natDegree_pow,natDegree_mul h.border_ne hn,hv,add_zero]
    rw [← Nat.le_sub_iff_add_le (by omega)]
    compute_degree; omega
  have hh := hl.multiply (mul_ne_zero h.border_ne hn)
  rw [← pow_succ'] at hh
  have hd := hh.sub hs
  rw [sub_zero] at hd
  apply hd.congr
  unfold secondNumerator
  exact ⟨0,by ring⟩

theorem AtIndex.second (h : AtIndex P Q m N 2 v) (hn : 2 < N) (hm : 0 < m)
    (hd : (border P).natDegree = m) :
    Amplitude (border P^3) (secondNumerator (border P) (border Q)
      (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2)) v := by
  obtain ⟨B,R,h,hr⟩ := h
  obtain ⟨V,H,Z,T,_,hp,hq⟩ := h.data
  have hp₀ := border_of_pad hp (by omega)
  have hq₀ := border_of_pad hq (by omega)
  rw [map_mul] at hp₀
  rw [map_add,map_mul,map_mul] at hq₀
  have he : x K^N ∣ P-B*V := ⟨Z,by rw [hp]; ring⟩
  have hp' : border P ≠ 0 := by rintro e; rw [e,natDegree_zero] at hd; omega
  have hv := right_ne_zero_of_mul (hp₀ ▸ hp')
  have hu : (border V).natDegree = 0 := by
    rw [hp₀,natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
    omega
  have hq' : x K^N ∣ Q-(R*V+H*B) := ⟨T,by rw [hq]; ring⟩
  have hp₁ := coeffX_eq he (by omega : 1 < N)
  have hq₁ := coeffX_eq hq' (by omega : 1 < N)
  have hp₂ := coeffX_eq he hn
  have hq₂ := coeffX_eq hq' hn
  rw [first_product] at hp₁
  rw [coeffX_add,first_product,first_product] at hq₁
  rw [two_product] at hp₂
  rw [coeffX_add,two_product,two_product] at hq₂
  have hb : border P ∣ border B := by
    have he := eq_C_of_natDegree_eq_zero hu
    have hc : (border V).coeff 0 ≠ 0 := fun hh => hv (by rw [he,hh,map_zero])
    refine ⟨C ((border V).coeff 0)⁻¹,?_⟩
    rw [hp₀,mul_assoc,he,coeff_C_zero,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  rw [hp₀,hq₀,hp₁,hq₁,hp₂,hq₂]
  apply (second_remainder h.monic hm h.low hu hv hr).congr
  rw [hp₀] at hb
  apply (pow_dvd_pow_of_dvd hb 3).trans
  refine ⟨secondNumerator (border V) (border H) (coeffX V 1) (coeffX H 1)
    (coeffX V 2) (coeffX H 2),?_⟩
  unfold secondNumerator
  ring

end J2.Residue
