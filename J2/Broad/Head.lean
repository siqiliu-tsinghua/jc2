module

public import J2.Eighteen.Degree
public import J2.CommonRow.Select
public import J2.Double.Normalize

/-! # Removing every column before the tenth at the simple zero -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow TwoRoots

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [CharZero K]

theorem powers (h : RowRel 2 3 p q) (hp : 0 < p.natDegree) (hq : q ≠ 0) :
    ∃ (t : K) (f : K[X]), t ≠ 0 ∧ f ≠ 0 ∧ C t*p = f^2 ∧ C t*q = f^3 := by
  have hn := ne_zero_of_natDegree_gt hp
  obtain ⟨t,ht,he⟩ := h.proportional (by decide) hn hq hp
  change q^2 = C t * p^3 at he
  have hd : p^2 ∣ q^2 := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow p (by decide)) _
  obtain ⟨f,hf⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  have hm : C t*p = f^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [hf] at he
    linear_combination -he
  refine ⟨t,f,ht,right_ne_zero_of_mul (hf ▸ hq : p*f ≠ 0),hm,?_⟩
  rw [hf,← mul_assoc,hm,pow_succ _ 2]

theorem select {s : Coords K} (h : Eighteen.Wide P Q s J) :
    ∃ (t : K) (f : K[X]), ∃ F g, t ≠ 0 ∧
      Expansion 2 3 F ∧ First (F 3 (MvPolynomial.C t*P) (MvPolynomial.C t*Q)) 10 g ∧
      C t * border P = f^2 ∧ C t * border Q = f^3 := by
  have hr : RowRel 2 3 (border P) (border Q) := by
    have hj := congrArg border h.source
    rw [border_localJac] at hj
    unfold RowRel
    norm_num at hj ⊢
    apply mul_left_cancel₀ (show (3:K[X]) ≠ 0 by norm_num)
    linear_combination hj
  obtain ⟨t,f,ht,hf,hp,hq⟩ := powers hr (by rw [h.small.degree];decide)
    (ne_zero_of_natDegree_gt (by rw [h.big.degree];decide : 0 < (border Q).natDegree))
  have ho : f.rootMultiplicity 0 = 1 := by
    have hr₀ : (border P).IsRoot 0 := by
      obtain ⟨U,_,he⟩ := h.from_small
      rw [he,IsRoot.def,← coeff_zero_eq_eval_zero]
      exact s.constant _ (by decide)
    have hn : border P ≠ 0 := ne_zero_of_natDegree_gt (by rw [h.small.degree];decide : 0 < (border P).natDegree)
    have hl := (rootMultiplicity_pos hn).mpr hr₀
    have hb : (border P).rootMultiplicity 0 ≤ 2 := by
      rw [row_order_zero]
      exact natTrailingDegree_le_of_ne_zero (by rw [border_coeff]; exact h.bottom)
    have hu := congrArg (rootMultiplicity 0) hp
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ht) hn),rootMultiplicity_C,
      order_pow hf] at hu
    omega
  have hh : Normalized 2 3 3 10 (MvPolynomial.C t*P) (MvPolynomial.C t*Q) f := by
    refine ⟨by decide,by decide,by decide,hf,by rw [map_mul,border_C,hp],
      by rw [map_mul,border_C,hq],C (t*t)*(C J*X),?_,MvPolynomial.C (t*t)*target s.u s.L s.a s.c J,?_,?_⟩
    · exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ht ht))
        (mul_ne_zero (C_ne_zero.mpr h.jn) X_ne_zero)
    · rw [localJac_scale]
      change MvPolynomial.C (t*t)*localJac 6 9 P Q = _
      rw [h.source,mul_left_comm]
    · simp [target_eq]
  obtain ⟨F,g,he,hg⟩ := hh.select_simple (by decide) (by decide) (by decide) ho
  exact ⟨_,_,_,_,ht,he,hg,hp,hq⟩

end J2.Broad
