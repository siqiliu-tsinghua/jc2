module

public import J2.Residue.Two
public import J2.Coefficients.Translation

/-! # Residue at infinity of the first variation of a rational function -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {A B U V : Polynomial K} {c : K}

/-- The proper part of U/A has no term of degree −1 at infinity.
The degree convention is used for denominators of degree at least two. -/
def NoResidue (A U : Polynomial K) : Prop :=
  ∃ R : Polynomial K, R.natDegree+2 ≤ A.natDegree ∧ A ∣ U-R

namespace NoResidue

theorem sub (h : NoResidue A U) (g : NoResidue A V) : NoResidue A (U-V) := by
  obtain ⟨R,hr,hd⟩ := h
  obtain ⟨S,hs,he⟩ := g
  refine ⟨R-S,by have := natDegree_sub_le R S; omega,?_⟩
  rw [sub_sub_sub_comm]
  exact dvd_sub hd he

theorem congr (h : NoResidue A U) (hd : A ∣ V-U) : NoResidue A V := by
  obtain ⟨R,hr,he⟩ := h
  exact ⟨R,hr,by simpa using dvd_add hd he⟩

theorem scale (h : NoResidue A U) (a : K) : NoResidue A (C a*U) := by
  obtain ⟨R,hr,hd⟩ := h
  refine ⟨C a*R,by have := natDegree_C_mul_le a R; omega,?_⟩
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hd _

theorem unscale (h : NoResidue A (C c*U)) (hc : c ≠ 0) : NoResidue A U := by
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] using h.scale c⁻¹

theorem cancel (h : NoResidue (A^2) (A*U)) (ha : 2 ≤ A.natDegree) : NoResidue A U := by
  obtain ⟨R,hr,T,he⟩ := h
  rw [natDegree_pow] at hr
  have hn : A ≠ 0 := by rintro rfl; simp at ha
  have he' : R = A*(U-A*T) := by linear_combination -he
  refine ⟨U-A*T,?_,T,by ring⟩
  by_cases hu : U-A*T = 0
  · simpa [hu]
  rw [he',natDegree_mul hn hu] at hr
  omega

/-- A derivative of a rational function has zero residue. -/
theorem differential (ha : 2 ≤ A.natDegree) (B : Polynomial K) :
    NoResidue (A^2) (A*derivative B-derivative A*B) := by
  let R := B % A
  have hr : R.natDegree < A.natDegree := natDegree_mod_lt B (by omega)
  have hb : B = R+A*(B/A) := (EuclideanDomain.mod_add_div B A).symm
  refine ⟨A*derivative R-derivative A*R,?_,derivative (B/A),?_⟩
  · rw [natDegree_pow]
    have h₁ := (natDegree_mul_le (p := A) (q := derivative R)).trans
      (Nat.add_le_add_left (natDegree_derivative_le R) _)
    have h₂ := (natDegree_mul_le (p := derivative A) (q := R)).trans
      (Nat.add_le_add_right (natDegree_derivative_le A) _)
    have := natDegree_sub_le (A*derivative R) (derivative A*R)
    omega
  have hd := congrArg derivative hb
  rw [derivative_add,derivative_mul] at hd
  linear_combination A*hd - derivative A*hb

end NoResidue

variable {P Q : Plane K} {m N : ℕ}

theorem first_product (P Q : Plane K) :
    coeffX (P*Q) 1 = border P*coeffX Q 1+coeffX P 1*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

private theorem lower_degree {m i : ℕ} (h : Bound (axis 1) P m)
    (hz : entry P i m = 0) (hm : 0 < m) : (coeffX P i).natDegree < m := by
  have hl : (coeffX P i).natDegree ≤ m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases he : j = m
    · rw [he,coeffX_coeff,hz]
    exact coeff_eq_zero_of_natDegree_lt ((h.horizontal_degree _).trans_lt (by omega))
  omega

private theorem sparse_product {i : ℕ} (hi : 0 < i)
    (hz : (∀ j, 0 < j → j < i → coeffX P j = 0) ∨
      (∀ j, 0 < j → j < i → coeffX Q j = 0)) :
    coeffX (P*Q) i = border P*coeffX Q i+coeffX P i*border Q := by
  rw [coeffX_mul,Finset.sum_range_succ,tsub_self,coeffX_zero,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hi),tsub_zero,coeffX_zero]
  intro j hj hne
  have := Finset.mem_range.mp hj
  rcases hz with h|h
  · rw [h j (by omega) this,zero_mul]
  rw [h (i-j) (by omega) (by omega),mul_zero]

/-- If the denominator is unchanged up to order i, the coefficient
of order i tests the same linearized fraction as a first variation. -/
theorem AtIndex.differential_of_gap {i : ℕ} (h : AtIndex P Q m N i 0) (hn : i < N)
    (hm : 2 ≤ m) (hd : (border P).natDegree = m) (hi : 0 < i)
    (hz : ∀ j, 0 < j → j < i → coeffX P j = 0) :
    NoResidue (border P^2) (border P*coeffX Q i-coeffX P i*border Q) := by
  obtain ⟨B,R,h,hr⟩ := h
  obtain ⟨V,H,Z,T,_,hp,hq⟩ := h.data
  have hp₀ := border_of_pad hp (by omega)
  have hq₀ := border_of_pad hq (by omega)
  rw [map_mul] at hp₀
  rw [map_add,map_mul,map_mul] at hq₀
  have hp₁ := coeffX_eq (show x K^N ∣ P-B*V from ⟨Z,by rw [hp]; ring⟩) hn
  have hq₁ := coeffX_eq (show x K^N ∣ Q-(R*V+H*B) from ⟨T,by rw [hq]; ring⟩) hn
  have hp' : border P ≠ 0 := by rintro he; rw [he,natDegree_zero] at hd; omega
  have hv := right_ne_zero_of_mul (hp₀ ▸ hp')
  have hu : (border V).natDegree = 0 := by
    rw [hp₀,natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
    omega
  have hb : border P ∣ border B := by
    have he := eq_C_of_natDegree_eq_zero hu
    have hc : (border V).coeff 0 ≠ 0 := fun hh => hv (by rw [he,hh,map_zero])
    refine ⟨C ((border V).coeff 0)⁻¹,?_⟩
    rw [hp₀,mul_assoc,he,coeff_C_zero,
      ← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  have vanish (j : ℕ) (hj : 0 < j) (hj' : j < i) :
      coeffX B j = 0 ∧ coeffX V j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have e := coeffX_eq (show x K^N ∣ P-B*V from ⟨Z,by rw [hp];ring⟩) (by omega : j < N)
      rw [hz j hj hj',sparse_product hj (.inl fun l hl hl' => (ih l hl' hl (by omega)).1)] at e
      have he := eq_neg_of_add_eq_zero_left e.symm
      have hB := lower_degree (i := j) h.monic.bound
        (by rw [← slice_coeff,h.monic.top,coeff_one];simp [hj.ne']) (by omega)
      by_cases hV : coeffX V j = 0
      · rw [hV,mul_zero,zero_add] at e
        exact ⟨(mul_eq_zero.mp e.symm).resolve_right hv,hV⟩
      have ht := natDegree_mul_le (p := coeffX B j) (q := border V)
      rw [← natDegree_neg,← he,natDegree_mul h.monic.border_ne hV,h.monic.border_degree] at ht
      omega
  rw [sparse_product hi (.inl fun j hj hj' => (vanish j hj hj').1)] at hp₁
  rw [coeffX_add,sparse_product hi (.inr fun j hj hj' => (vanish j hj hj').2),
    sparse_product hi (.inr fun j hj hj' => (vanish j hj hj').1)] at hq₁
  refine ⟨border V^2*(border B*coeffX R i-coeffX B i*border R),?_,?_⟩
  · have hB := lower_degree (i := i) h.monic.bound
      (by rw [← slice_coeff,h.monic.top,coeff_one]; simp [hi.ne']) (by omega)
    have low : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; exact h.low
    have hR := lower_degree low hr (by omega)
    have hR' := low.horizontal_degree 0
    rw [coeffX_zero] at hR'
    have h₁ := natDegree_mul_le (p := border B) (q := coeffX R i)
    rw [h.monic.border_degree] at h₁
    have h₂ := natDegree_mul_le (p := coeffX B i) (q := border R)
    have h₃ := natDegree_sub_le (border B*coeffX R i) (coeffX B i*border R)
    have h₄ := natDegree_mul_le (p := border V^2)
      (q := border B*coeffX R i-coeffX B i*border R)
    rw [natDegree_pow,hu] at h₄
    rw [natDegree_pow,hd]
    omega
  rw [hp₀,hq₀,hp₁,hq₁]
  rw [hp₀] at hb
  exact (pow_dvd_pow_of_dvd hb 2).trans ⟨border V*coeffX H i-coeffX V i*border H,by ring⟩

/-- When the border has full degree, observing the first variation of
the local residue suffices to test the ordinary fraction over the field. -/
theorem AtIndex.differential (h : AtIndex P Q m N 1 0) (hn : 1 < N)
    (hm : 2 ≤ m) (hd : (border P).natDegree = m) :
    NoResidue (border P^2) (border P*coeffX Q 1-coeffX P 1*border Q) := by
  exact h.differential_of_gap hn hm hd (by decide) (by intros; omega)

end J2.Residue
