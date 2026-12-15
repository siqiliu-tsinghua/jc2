module

public import J2.Residue.NextAmplitude
public import J2.Residue.Linear

/-! # Third variation when the first rows have been removed -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q H G R B V : Plane K} {m N i : ℕ} {v z J : K}

theorem third_product (hp : coeffX P 1 = 0) (hq : coeffX Q 1 = 0) :
    coeffX (P*Q) 3 = border P*coeffX Q 3+coeffX P 3*border Q := by
  norm_num [coeffX_mul,Finset.sum_range_succ,hp,hq]

theorem AtIndex.third (h : AtIndex P Q m N 3 v) (hn : 3 < N) (hm : 0 < m)
    (hd : (border P).natDegree = m) (hs : coeffX P 1 = 0) (ht' : coeffX Q 1 = 0) :
    Amplitude (border P^2) (border P*coeffX Q 3-coeffX P 3*border Q) v := by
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
  have hf := factor_stationary h.monic (by omega) hv hu
    ((coeffX_eq he (by omega : 1 < N)).symm.trans hs)
  have he' : x K^N ∣ Q-(R*V+H*B) := ⟨T,by rw [hq]; ring⟩
  have ht := coeffX_eq he' (by omega : 1 < N)
  rw [ht',coeffX_add,first_product,first_product,hf.1,hf.2,mul_zero,mul_zero,zero_add,zero_add] at ht
  have hR : coeffX R 1 = 0 := by
    have hl : Bound (axis 1) R (↑(m-1:ℕ)) := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]; exact h.low
    have hh : border B ∣ coeffX R 1*border V := ⟨-coeffX H 1,by linear_combination -ht⟩
    exact (mul_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hh (natDegree_mul_le.trans_lt
      (by rw [h.monic.border_degree,hu]; have := hl.horizontal_degree 1; omega)))).resolve_right hv
  rw [hR,zero_mul,zero_add] at ht
  have hH := (mul_eq_zero.mp ht.symm).resolve_right h.monic.border_ne
  have hp₁ := coeffX_eq he hn
  have hq₁ := coeffX_eq he' hn
  rw [third_product hf.1 hf.2] at hp₁
  rw [coeffX_add,third_product hR hf.2,third_product hH hf.1] at hq₁
  have hb : border P ∣ border B := by
    have he := eq_C_of_natDegree_eq_zero hu
    have hc : (border V).coeff 0 ≠ 0 := fun hh => hv (by rw [he,hh,map_zero])
    refine ⟨C ((border V).coeff 0)⁻¹,?_⟩
    rw [hp₀,mul_assoc,he,coeff_C_zero,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  obtain ⟨h₁,h₂⟩ := varied_remainder h.monic (by omega) (by decide : 0 < 3) h.low hu hr
  refine ⟨border V^2*(border B*coeffX R 3-coeffX B 3*border R),?_,?_,?_⟩
  · rwa [natDegree_pow,hd]
  · rw [natDegree_pow,hd,leadingCoeff_pow,hp₀]
    exact h₂
  rw [hp₀,hq₀,hp₁,hq₁]
  rw [hp₀] at hb
  exact (pow_dvd_pow_of_dvd hb 2).trans ⟨border V*coeffX H 3-coeffX V 3*border H,by ring⟩


theorem AtIndex.remove (h : AtIndex P Q m N i v) (H : Plane K) :
    AtIndex P (Q-P*H) m N i v := by
  obtain ⟨B,R,h,hr⟩ := h
  exact ⟨_,_,h.sub_multiple H,hr⟩

end J2.Residue
