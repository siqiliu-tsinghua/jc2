module

public import J2.Double.Normalize
public import J2.Poles.Outer
public import J2.Residue.Equality
public import J2.Local.Terminal

/-! # Normalizing a column before moving its center -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K}
    {r s m n D c k γ : ℕ} {a : K}

theorem Starts.C_mul (h : Starts P n) (ha : a ≠ 0) : Starts (C a*P) n := by
  have hn := Polynomial.C_ne_zero.mpr ha
  exact ⟨by rw [map_mul,border_C]; exact mul_ne_zero hn h.ne,
    by rw [map_mul,border_C,Polynomial.natTrailingDegree_mul hn h.ne,
      Polynomial.natTrailingDegree_C,zero_add,h.ord]⟩

theorem Chart.C_mul (h : Chart P Q r s D c k) (ha : a ≠ 0) :
    Chart (C a*P) Q r s D c k := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  refine ⟨h.left,h.right,h.coprime,h.dp,h.heavy,h.bound,h.first.C_mul ha,
    h.second,a*J,mul_ne_zero ha hJ,?_⟩
  simpa only [map_one,one_mul,mul_one,hj,← mul_assoc,← map_mul] using
    localJac_scale (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q a 1

theorem Chart.make_monic (h : Chart P Q r s D c k) (hd : (border P).natDegree = m) :
    ∃ a : K, a ≠ 0 ∧ Chart (C a*P) Q r s D c k ∧ (border (C a*P)).coeff m = 1 := by
  have ha := Polynomial.leadingCoeff_ne_zero.mpr h.first.ne
  exact ⟨_,inv_ne_zero ha,h.C_mul (inv_ne_zero ha),
    by rw [map_mul,border_C,Polynomial.coeff_C_mul,← hd,Polynomial.coeff_natDegree,
      inv_mul_cancel₀ ha]⟩

theorem Shifts.table (h : Shifts r s c k P Q U V)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hm : 0 < m) (hg : 0 < γ) (hc : c ≤ γ+1) (hd : (border P).coeff m = 1) :
    ∃ R, Table U V R m n γ := by
  obtain ⟨h₁,h₂⟩ := h.bounds (w := dir 1 γ) (by intro i hi hl; rw [dir_zero,dir_one]; omega) hp hq
  rw [dir_one] at h₁ h₂
  exact Residue.table ⟨h₁.axis_of_level (by omega),
    by rw [h₁.slice_corner,h.border_eq.1,hd,map_one]⟩ hm hg h₁ h₂

theorem Chart.guide [CharZero K] [IsAlgClosed K] (h : Chart P Q r s D c k)
    (hl : k < D) (hh : 1 < c) (hd : (border P).natDegree = r*D)
    (hp : Level (dir 1 1) P (r*D)) : Level (dir 1 1) Q (s*D) := by
  have h₁ := Nat.mul_pos h.rp h.dp
  have ho : (border P).rootMultiplicity 0 = r*k := by rw [row_order_zero,h.first.ord]
  have ht : Tall P (↑(r*D:ℕ)) c (border P) := by
    refine ⟨by omega,by omega,layer_border rfl h.first.ne _,
      not_full_of_order h.first.ne (z := 0) ?_ ?_,?_⟩
    · rw [ho]; exact Nat.mul_pos h.rp h.kp
    · rw [ho,hd]; exact Nat.mul_lt_mul_of_pos_left hl h.rp
    · rw [hd]; exact_mod_cast (lt_mul_of_one_lt_left h₁ hh)
  obtain ⟨J,hJ,hj⟩ := h.equation
  have hi : (↑((r+s)*D-c:ℕ):ℤ) = ↑(r*D:ℕ)+↑(s*D:ℕ)-(c:ℤ) := by
    rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]
  have hg : Guides P (↑(r*D*1:ℕ)) Q (↑(s*D*1:ℕ)) (↑(s*D*1:ℕ)) := by
    simpa only [mul_one] using
      (ht.outer (layer_border rfl h.second.ne _) hJ hi hj).1
  apply hg.bound_at h₁ (by decide) _ (fun hz => h.second.ne (by rw [hz,map_zero])) hp
  rw [mem_support_iff,← border_coeff,← hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.first.ne

end J2
