module

public import J2.Residue.Amplitude

/-! # Low-degree representatives for variations with a full border -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R V : Plane K} {m N i : ℕ} {v : K}

theorem upper_below (h : MonicY B m) (hm : 0 < m) (hi : 0 < i) :
    (coeffX B i).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = m
  · rw [he,coeffX_coeff,← slice_coeff,h.top,coeff_one,ite_eq_right hi.ne']
  exact coeff_eq_zero_of_natDegree_lt ((h.bound.horizontal_degree _).trans_lt (by omega))

theorem next_product (hi : i = 1 ∨ i = 2)
    (hp : i = 2 → coeffX P 1 = 0 ∨ coeffX Q 1 = 0) :
    coeffX (P*Q) i = border P*coeffX Q i+coeffX P i*border Q := by
  rcases hi with rfl|rfl
  · exact first_product ..
  rcases hp rfl with h|h <;> simp [coeffX_mul,Finset.sum_range_succ,h]

theorem factor_stationary (h : MonicY B m) (hm : 0 < m)
    (hv : border V ≠ 0) (hu : (border V).natDegree = 0) (hp : coeffX (B*V) 1 = 0) :
    coeffX B 1 = 0 ∧ coeffX V 1 = 0 := by
  rw [first_product] at hp
  have hd : border B ∣ coeffX B 1*border V := ⟨-coeffX V 1,by linear_combination hp⟩
  have he := eq_zero_of_dvd_of_natDegree_lt hd
    (natDegree_mul_le.trans_lt (by
      have := upper_below h hm (show 0 < 1 by decide)
      rw [h.border_degree,hu]
      omega))
  rw [he,add_zero] at hp
  exact ⟨(mul_eq_zero.mp he).resolve_right hv,(mul_eq_zero.mp hp).resolve_left h.border_ne⟩

theorem varied_remainder (h : MonicY B m) (hm : 0 < m) (hi : 0 < i)
    (hr : Low R m) (hv : (border V).natDegree = 0)
    (he : entry R i (m-1) = v) :
    let T := border V^2*(border B*coeffX R i-coeffX B i*border R)
    T.natDegree < 2*m ∧ T.coeff (2*m-1) = v*(border B*border V).leadingCoeff^2 := by
  have low : Bound (axis 1) R (↑(m-1:ℕ)) := by
    rw [Nat.cast_sub hm,Nat.cast_one]; exact hr
  have h₁ := low.horizontal_degree 0
  rw [coeffX_zero] at h₁
  have h₂ := low.horizontal_degree i
  have h₃ := upper_below h hm hi
  have h₄ : (coeffX B i*border R).natDegree < 2*m-1 := natDegree_mul_le.trans_lt (by omega)
  have h₅ : (border B*coeffX R i).natDegree ≤ 2*m-1 :=
    natDegree_mul_le.trans (by rw [h.border_degree]; omega)
  have hl := (natDegree_sub_le (border B*coeffX R i) (coeffX B i*border R)).trans
    (max_le h₅ h₄.le)
  dsimp only
  constructor
  · exact natDegree_mul_le.trans_lt (by rw [natDegree_pow,hv]; omega)
  rw [show 2*m-1 = 0+(2*m-1) by omega,
    coeff_mul_add_eq_of_natDegree_le (by rw [natDegree_pow,hv]) hl,
    coeff_sub,coeff_eq_zero_of_natDegree_lt h₄,sub_zero,
    show 2*m-1 = m+(m-1) by omega,coeff_mul_add_eq_of_natDegree_le h.border_degree.le h₂,
    coeffX_coeff,he,leadingCoeff_mul,h.border_monic,← h.border_degree,coeff_natDegree,
    h.border_monic]
  have hc : (border V^2).coeff 0 = (border V).leadingCoeff^2 := by
    rw [← leadingCoeff_pow,← coeff_natDegree (p := border V^2),natDegree_pow,hv,mul_zero]
  rw [hc]
  ring

/-- The same rational formula computes the second variation when the
first denominator row vanishes. No hypothesis on the first numerator row
is required. -/
theorem AtIndex.amplitude (h : AtIndex P Q m N i v) (hn : i < N) (hm : 0 < m)
    (hd : (border P).natDegree = m) (hi : i = 1 ∨ i = 2)
    (hs : i = 2 → coeffX P 1 = 0) :
    Amplitude (border P^2) (border P*coeffX Q i-coeffX P i*border Q) v := by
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
  have hf (e : i = 2) : coeffX B 1 = 0 ∧ coeffX V 1 = 0 :=
    factor_stationary h.monic hm hv hu ((coeffX_eq he (by omega : 1 < N)).symm.trans (hs e))
  have hp₁ := coeffX_eq he hn
  have hq₁ := coeffX_eq (show x K^N ∣ Q-(R*V+H*B) from ⟨T,by rw [hq]; ring⟩) hn
  rw [next_product hi (fun e => .inl (hf e).1)] at hp₁
  rw [coeffX_add,next_product hi (fun e => .inr (hf e).2),
    next_product hi (fun e => .inr (hf e).1)] at hq₁
  have hb : border P ∣ border B := by
    have he := eq_C_of_natDegree_eq_zero hu
    have hc : (border V).coeff 0 ≠ 0 := fun hh => hv (by rw [he,hh,map_zero])
    refine ⟨C ((border V).coeff 0)⁻¹,?_⟩
    rw [hp₀,mul_assoc,he,coeff_C_zero,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  obtain ⟨h₁,h₂⟩ := varied_remainder h.monic hm (by omega) h.low hu hr
  refine ⟨border V^2*(border B*coeffX R i-coeffX B i*border R),?_,?_,?_⟩
  · rwa [natDegree_pow,hd]
  · rw [natDegree_pow,hd,leadingCoeff_pow,hp₀]
    exact h₂
  rw [hp₀,hq₀,hp₁,hq₁]
  rw [hp₀] at hb
  exact (pow_dvd_pow_of_dvd hb 2).trans ⟨border V*coeffX H i-coeffX V i*border H,by ring⟩

end J2.Residue
