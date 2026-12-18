module

public import J2.Split360.Nine.Heavy

/-! # Nonvanishing and ratio of the two polar coefficients -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
open GD (Agree)


theorem quadratic_zero (hb : b ≠ 0) : (quad b).eval b⁻¹=0 := by
  rw [quad,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,← mul_pow,mul_inv_cancel₀ hb,
    one_pow,sub_self]

theorem nonzero_pole (hb : b ≠ 0) (hf : f.coeff 11=0)
    (h : Agree 18 (quad b*(9*f)) g) (hg : g.natDegree ≤ 12) (hn : g.eval b⁻¹ ≠ 0) :
    f.coeff 12 ≠ 0 := by
  intro he
  obtain ⟨p,hp,ht⟩ := truncate f (by decide : 0<13)
  have hd : p.natDegree ≤ 10 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases lt_or_ge j 13 with hm|hm
    · rw [ht.coeff hm]
      rcases (by omega : j=11 ∨ j=12) with rfl|rfl <;> assumption
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hw := (GD.Agree.refl (quad b)).mul ((GD.Agree.refl 9).mul ht)
  have hh : (quad b*(9*p)).natDegree < 13 := by
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt
      (Nat.add_le_add (quad_degree b) natDegree_mul_le) ?_)
    simp; omega
  have hv := short_jet_eq (hw.trans (h.lower (by decide))) hh (by omega)
  apply hn
  rw [← hv,eval_mul,quadratic_zero hb,zero_mul]

theorem pole_step [CharZero K] (h : Agree 18 (quad b*(9*f)) g) (hg : g.natDegree ≤ 12) :
    f.coeff 14=b^2*f.coeff 12 := by
  have ht := h.coeff (by decide : 14<18)
  rw [quad,sub_mul,one_mul,coeff_sub,coeff_ofNat_mul,mul_assoc,coeff_C_mul,
    show 14=12+2 by decide,coeff_X_pow_mul,coeff_ofNat_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 12+2)] at ht
  apply mul_left_cancel₀ (by norm_num : (9:K)≠0)
  linear_combination ht

theorem Heavy.pole [CharZero K] (h : Heavy P Q b) :
    (term 3 30 P 12).coeff 7 ≠ 0 ∧
    (term 3 30 P 14).coeff 8=b^2*(term 3 30 P 12).coeff 7 := by
  obtain ⟨Z,hz,hn,he⟩ := h.angle.quotient.2
  have ht : (rowAt 3 Q 2).coeff 11=0 := by rw [rowAt_entry,h.entry,ite_eq_right (by decide)]
  have hv := nonzero_pole h.angle.nz ht he hz hn
  have hr := pole_step he hz
  rw [← h.next 3 6] at hv
  rw [← h.next 3 7,← h.next 3 6] at hr
  exact ⟨hv,hr⟩

end J2.Split360.Nine
