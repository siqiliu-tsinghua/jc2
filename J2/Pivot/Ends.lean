module

public import J2.Pivot.Place

/-! # Comparing the order at zero and the degree of a polynomial via the same place -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {f : Polynomial K} {m n a b : ℕ}

namespace Point
variable (h : Point K L)

theorem eval_unit (hm : 0 < m) (hf : f.coeff 0 ≠ 0) :
    h.ν (f.eval₂ h.ι (h.e^m)) = 1 := by
  have hz : h.ρ (f.eval₂ h.incl (h.t^m)) = h.κ (f.coeff 0) := by
    rw [hom_eval₂,map_pow,h.red,zero_pow hm.ne',coeff_zero_eq_eval_zero]
    exact (by simpa using eval₂_at_apply (p := f) h.κ 0)
  have he := h.val _ (hz.trans_ne ((_root_.map_ne_zero h.κ).mpr hf))
  change h.ν (h.O.subtype (f.eval₂ h.incl (h.t^m))) = 1 at he
  rw [hom_eval₂,map_pow] at he
  exact he

theorem incoming (hm : 0 < m) (hf : f ≠ 0) :
    h.ν (f.eval₂ h.ι (h.e^m)) = h.r^(m*f.natTrailingDegree) := by
  have hx : X^f.natTrailingDegree ∣ f :=
    X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨g,hg⟩ := hx
  have hz : g.coeff 0 ≠ 0 := by
    rw [← coeff_X_pow_mul g f.natTrailingDegree,zero_add,← hg]
    exact coeff_natTrailingDegree_ne_zero.mpr hf
  conv_lhs => rw [hg,eval₂_mul,eval₂_pow,eval₂_X,map_mul,h.eval_unit hm hz,mul_one,
    map_pow,map_pow]
  rw [pow_mul]

theorem outgoing (hn : 0 < n) (hf : f ≠ 0) :
    h.ν (f.eval₂ h.ι (h.e^n)⁻¹)*h.r^(n*f.natDegree) = 1 := by
  let _ := invertibleOfNonzero (inv_ne_zero (pow_ne_zero n h.en))
  have he := eval₂_reverse_mul_pow h.ι (h.e^n)⁻¹ f
  have hz : f.reverse.coeff 0 ≠ 0 := by
    rw [coeff_reverse,revAt_zero,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  rw [invOf_eq_inv,inv_inv] at he
  rw [← he,map_mul,h.eval_unit hn hz,one_mul,map_pow,map_inv₀,map_pow,pow_mul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h.rp.ne'))]

theorem compare (hm : 0 < m) (hn : 0 < n) (hf : f ≠ 0)
    (hp : h.ν (f.eval₂ h.ι (h.e^m)) ≤ h.r^a)
    (hq : h.ν (f.eval₂ h.ι (h.e^n)⁻¹)*h.r^b ≤ 1) :
    a*n ≤ b*m := by
  rw [h.incoming hm hf] at hp
  have ha := (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp hp
  have hb : n*f.natDegree ≤ b := by
    apply (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mp
    have ho := h.outgoing hn hf
    exact le_of_mul_le_mul_left (hq.trans_eq ho.symm)
      (lt_of_le_of_ne zero_le (fun hz => by rw [← hz,zero_mul] at ho; exact zero_ne_one ho))
  calc
    _ ≤ (m*f.natDegree)*n := Nat.mul_le_mul_right _ (ha.trans
      (Nat.mul_le_mul_left _ f.natTrailingDegree_le_natDegree))
    _ = (n*f.natDegree)*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

end Point

end J2.Pivot
