module

public import J2.ThreeEightyFour.AtlasEncode
public import J2.ThreeEightyFour.Atlas.Seventeen.Coordinates

/-! # The three parameters of the degree-six angular system -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t k u y b r i s : K}

namespace Seventeen

def entry (j : ℕ) := db0[j]?.getD 0

theorem input1 : Form.test (12,6,7) 43 504
    (inputForm 0 0 1-.third*entry 0) = true := by decide +kernel

theorem input2 : Form.test (12,6,7) 43 504
    (inputForm 0 0 2-entry 1) = true := by decide +kernel

theorem input3 : Form.test (12,6,7) 43 504
    (inputForm 0 0 3-ec₀ .fst*entry 2) = true := by decide +kernel

variable [CharP K 43]

set_option maxHeartbeats 1200000 in
theorem constant_ne (h : Marked A D L f U V Z w k u y 0 0) (ha : A.natDegree = 12) :
    c₀ k ≠ 0 := by
  intro hc
  have n9 : (9:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat,map_ofNat] using
      C_ne_zero.mpr (Good.natCast_nonzero (K := K) (by decide : 0 < 9) (by decide : 9 < 43))
  have n108 : (108:K[X]) ≠ 0 := by
    have h43 : (43:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 43
    rw [show (108:K[X]) = 22 by linear_combination 2*h43]
    simpa only [Nat.cast_ofNat,map_ofNat] using
      C_ne_zero.mpr (Good.natCast_nonzero (K := K) (by decide : 0 < 22) (by decide : 22 < 43))
  have dw : w.natDegree ≤ 0 := by
    rw [h.ww,hc]
    simp [line]
  have dz : Z.natDegree ≤ 1 := by rw [h.zz,line]; compute_degree; all_goals omega
  have du : U.natDegree ≤ 2 := by rw [h.uu,line]; compute_degree; all_goals omega
  have dv : V.natDegree ≤ 3 := by rw [h.vv,line]; compute_degree; all_goals omega
  have df : f.natDegree ≤ 4 := by
    by_cases h0 : f = 0
    · simp [h0]
    have hh : (-9*f).natDegree ≤ 4 := by rw [h.ff,line]; compute_degree; all_goals omega
    rwa [natDegree_mul (neg_ne_zero.mpr n9) h0,natDegree_neg,natDegree_ofNat,zero_add] at hh
  have dl : L.natDegree ≤ 5 := by
    by_cases h0 : L = 0
    · simp [h0]
    let e := line (1-k) y⁻¹
    have hl : 108*L = line (c₀ k) 0-144*e*f-64*e^2*V+8*e*w := by
      unfold e
      linear_combination -h.ll
    have hh : (108*L).natDegree ≤ 5 := by
      rw [hl]
      unfold e line
      compute_degree
      all_goals omega
    rwa [natDegree_mul n108 h0,natDegree_ofNat,zero_add] at hh
  have : A.natDegree ≤ 10 := by rw [h.aa]; compute_degree; all_goals omega
  omega

theorem inputs (m : Mark 6 k u y b r) (h : Marked A D L f U V Z w k u y b r)
    (ha : A.natDegree = 12) : Zeroes (env k u y b) db0 := by
  obtain ⟨rfl,rfl⟩ := m.six rfl
  obtain ⟨h₁,h₂,h₃,_⟩ := h.samples_zero m.nz
  have v1 := Form.verified (env k u y 0) (by decide) (by decide) input1
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),Form.eval_ofNat,Nat.cast_zero] at v1
  rw [h₁,zero_sub,neg_eq_zero,Form.eval_mul,Form.eval_third] at v1
  have v2 := Form.verified (env k u y 0) (by decide) (by decide) input2
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),Form.eval_ofNat,Nat.cast_zero] at v2
  rw [h₂,zero_sub,neg_eq_zero] at v2
  have v3 := Form.verified (env k u y 0) (by decide) (by decide) input3
  rw [Form.eval_sub,inputForm_eval _ _ (by decide),Form.eval_ofNat,Nat.cast_zero] at v3
  have he : Form.eval (env k u y 0) (ec₀ .fst) = c₀ k := by
    simp only [ec₀,c₀,Form.eval_add,Form.eval_mul,Form.eval_fst,env,pow_succ,pow_zero,one_mul]
    rw [Form.eval_ofNat,Form.eval_ofNat,Form.eval_ofNat]
    norm_num
  rw [h₃,zero_sub,neg_eq_zero,Form.eval_mul,he] at v3
  exact ⟨(mul_eq_zero.mp v1).resolve_left m.nz,v2,
    (mul_eq_zero.mp v3).resolve_left (constant_ne h ha),trivial⟩

theorem representation (m : Mark 6 k u y b r) (h : Marked A D L f U V Z w k u y b r)
    (ha : A.natDegree = 12) :
    let E := env k u y b
    Form.eval E equation = 0 ∧ Form.eval E second = u ∧ Form.eval E ratio = y := by
  have ht := coordinates m.nz (inputs m h ha)
  exact ⟨equation_eval ht,second_eval ht,ratio_eval ht⟩

end Seventeen

end J2.ThreeEightyFour.Atlas
