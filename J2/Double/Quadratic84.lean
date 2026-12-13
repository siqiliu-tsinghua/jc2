module

public import J2.Double.Quadratic
public import J2.Double.Input
public import J2.Univariate.Valuation

/-! # The (1,2) endpoint of (56,84) -/

@[expose] public section
noncomputable section
namespace J2.Double.Quadratic

variable {K : Type*} [Field K] [CharZero K] {S T L P Q H : Plane K}
  {G : Polynomial K} {J z : K}

section

local notation "U" => slice T 1
local notation "V" => slice T 0

open Polynomial in
theorem shift_nonzero (h : Small 7 2 4 32 1 2 S T L G J) : G.eval 0 ≠ 0 := by
  have hd : (border S).natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [← slice_border,h.s_high hn,eval_zero]
    · rw [← slice_border,h.s_top,eval_one]; exact one_ne_zero
  have hf : border S ≠ 0 := fun hz => h.shifted (by rw [hz,eval_zero])
  obtain ⟨w,hw⟩ := h.marked
  obtain ⟨a,ha,he⟩ := full_multiplicity hf hd hw
  have h₁ : (border S).coeff 1 = 0 := by rw [← slice_border,s1 h,eval_zero]
  rw [he,coeff_C_mul] at h₁
  have h₂ := (mul_eq_zero.mp h₁).resolve_left ha
  rw [sub_sq] at h₂
  simp [coeff_X_pow,← map_pow] at h₂
  have hw' : w = 0 := h₂
  intro hG
  apply h.shifted
  simp [hG,he,hw']

open Polynomial in
theorem no84 (h : Small 7 2 4 32 1 2 S T L G J) : False := by
  have e := top_row h
  rw [pow_one,moveY,slice_sub,slice_along,ite_eq_right (by decide),
    show slice (y K) 2 = 0 by simpa using slice_y_pow (K := K) 1 2,sub_self,
    mul_zero,mul_zero] at e
  have hz := euler_zero ((mul_eq_zero.mp e.symm).resolve_left (by norm_num)) (by decide)
  have he := constant_row h hz
  rw [pow_one,moveY,slice_sub,slice_along,ite_eq_left rfl,
    show slice (y K) 0 = 0 by simpa using slice_y_pow (K := K) 1 0,zero_sub,
    mul_neg,mul_neg,neg_inj] at he
  have hi : eulerOp 63 2 (U^3) = C J*(X^32*G) := he.symm
  have hg := shift_nonzero h
  have hgn : G ≠ 0 := fun hg' => hg (by rw [hg',eval_zero])
  have hn := nz_of_euler_ne hi (mul_ne_zero (C_ne_zero.mpr h.jn)
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hgn))
  have hu : U ≠ 0 := fun hu => hn (by rw [hu,zero_pow (by decide : 3 ≠ 0)])
  have hd : X^32 ∣ U^3 := euler_dvd hi
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (by intro i _; omega)
  have hl := xt_of_dvd hn hd
  rw [trailing_pow _ hu] at hl
  have ht : X^33 ∣ U^3 := dvd_of_xt (by rw [trailing_pow _ hu]; omega)
  have hh := X_pow_dvd_iff.mp ht 32 (by decide)
  have ha := congrArg (fun p : Polynomial K => p.coeff 32) hi
  rw [coeff_eulerOp,hh,mul_zero,coeff_C_mul,mul_comm (X^32),coeff_mul_X_pow',
    ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at ha
  exact mul_ne_zero h.jn hg ha.symm

end

variable [IsAlgClosed K]

theorem exclude84 (h : Branch P Q H z 28 2 3 21 7 4 1 7 3 5) : False := by
  have ht : (col H).rootMultiplicity 0 = 2 := by
    obtain ⟨h₁,h₂⟩ := h.col_zero
    omega
  obtain ⟨U,V,p,q,J,hp,hq,h',t,hU⟩ := h.direct rfl (by decide) (by decide)
    (by decide : Nat.Coprime 4 3) (by decide) (by decide +kernel)
    (by norm_num; intro r h₁ h₂; omega)
  obtain ⟨W,Z,h'',hl,hl',hw,hz⟩ := h'.lower (by decide) hU
    (by intro n hn; rw [inward_zero,inward_one]; omega) t.first t.second
  obtain ⟨hn,hd,hk,hm⟩ := h.moved
  obtain ⟨A,B,f,κ,hg⟩ := turn_pair (γ := 4) (k := 5) (j := 1) (by decide) hn hd hk
    (neg_ne_zero.mpr (pow_ne_zero 4 h.root_ne)) (hm.trans ht) hp hq h'' (by decide) hw hz
    (turn_level hw hl (by intro i j hi hj; norm_num at hi hj ⊢; omega))
    (turn_level hz hl' (by intro i j hi hj; norm_num at hi hj ⊢; omega))
  obtain ⟨S,T,L,G,hS⟩ := hg.small (by decide) (by decide) (by decide) (by decide) (by decide)
  exact no84 hS

end J2.Double.Quadratic
