module

public import J2.Twenty345.Local

/-! # Both terminal residues with the same choice of seventh root -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial
open scoped Classical

open Poles Residue Minors OneFifty GD
variable {K : Type*} [Field K] [CharZero K] {A B R D : K[X]} {u L a v w : K}

structure EndScale (A B : K[X]) (u L a : K) : Prop where
  unit : u ≠ 0
  ne : a ≠ 0
  first : 4*A = C (u^2)*six (C a)
  second : 32*B = C (u^3)*nine (C a)
  source : 64*L = 189*a^7*u^5

theorem endScale (h : EndForm 2 3 3 2 A B u L) (hu : u ≠ 0) (hn : L ≠ 0) :
    ∃ a, EndScale A B u L a := by
  have hs : OneFifty.Shape (unitLeading A) (unitLeading B) := by
    refine shape_of_pair (J := L) h.da h.db ?_ ?_ (by simpa using h.eqn) hn
    · intro j h₀ h₂ h₄ h₆
      rcases le_or_gt j (2*3) with hj|hj
      · exact h.first j hj (by omega)
      exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hj)
    · intro j h₁ h₃ h₅ h₇ h₉
      rcases le_or_gt j (3*3) with hj|hj
      · exact h.second j hj (by omega)
      exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj)
  obtain ⟨a,ha,h₄,h₃₂⟩ := hs.scaled
  have hl : A.leadingCoeff = u^2 := by rw [← coeff_natDegree,h.da,h.leadA]
  have hm : B.leadingCoeff = u^3 := by rw [← coeff_natDegree,h.db,h.leadB]
  have hA : 4*A = C (u^2)*six (C a) := by
    rw [← h₄,unitLeading,hl,mul_left_comm,← mul_assoc (C _),mul_comm (C _) A,
      mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hu),map_one,mul_one]
  have hB : 32*B = C (u^3)*nine (C a) := by
    rw [← h₃₂,unitLeading,hm,mul_left_comm,← mul_assoc (C _),mul_comm (C _) B,
      mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hu),map_one,mul_one]
  refine ⟨a,hu,ha,hA,hB,?_⟩
  have ht : ((4:K[X])*A).coeff 0 = u^2*(3*a^3) := by
    rw [hA,coeff_C_mul,coeff_zero_eq_eval_zero]
    simp [six]
  have ht' : ((32:K[X])*B).coeff 1 = u^3*(63*a^4) := by
    rw [hB,coeff_C_mul]
    simp [nine,coeff_add,coeff_mul_X_pow',coeff_mul_X,coeff_zero_eq_eval_zero]
  rw [coeff_ofNat_mul] at ht ht'
  have he : 2*A*derivative B-3*derivative A*B = C L := by simpa using h.eqn
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) he
  have hz := h.second 0 (by decide) (by decide)
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ] at e₀
  norm_num [hz] at e₀
  linear_combination -64*e₀ + 32*B.coeff 1*ht + 3*u^2*a^3*ht'

def remBase (a : K) :=
  C (39*a^4)*X^1 + C (36*a^3)*X^3 + C (24*a^2)*X^5

omit [CharZero K] in
theorem base_identity (a : K) : six (C a) ∣ nine (C a)-remBase a := by
  refine ⟨8*X^3+8*C a*X,?_⟩
  simp only [nine,six,remBase,map_mul,map_pow,map_ofNat]
  ring


namespace EndScale
variable (h : EndScale A B u L a)
include h

omit [CharZero K] in
private theorem compare_rem {j : ℕ} (ha : A.natDegree = 6)
    (hd : R.degree < 6) (hv : R.coeff 5 = v*u^2)
    (hr : A ∣ C w*X^j*B-R)
    (hm : six (C a) ∣ X^j*nine (C a)-D) (hl : ∀ k, 6 ≤ k → D.coeff k = 0) :
    32*v = u*w*D.coeff 5 := by
  have he : A ∣ C (u^2)*six (C a) := h.first ▸ dvd_mul_left A 4
  have hg : A ∣ C (u^2)*C (u^3)*C w*D - C (u^2)*32*R := by
    obtain ⟨H,hH⟩ := he
    obtain ⟨S,hS⟩ := hr
    obtain ⟨T,hT⟩ := hm
    refine ⟨C (u^2)*32*S-C (u^3)*C w*H*T,?_⟩
    linear_combination C (u^2)*32*hS - C (u^2)*C w*X^j*h.second -
      C (u^2)*C (u^3)*C w*hT - C (u^3)*C w*T*hH
  have hz : C (u^2)*C (u^3)*C w*D - C (u^2)*32*R = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hg hn
    rw [ha] at hh
    have e := coeff_natDegree (p := C (u^2)*C (u^3)*C w*D - C (u^2)*32*R)
    simp only [mul_assoc] at hn hh e
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_ofNat_mul,hl _ hh,
      (degree_lt_iff_coeff_zero R 6).mp hd _ hh] at e
    simp only [mul_zero,sub_zero] at e
    exact hn (leadingCoeff_eq_zero.mp e.symm)
  have hh := congrArg (fun p : K[X] => p.coeff 5) hz
  simp only [mul_assoc,coeff_sub,coeff_C_mul,coeff_ofNat_mul,coeff_zero,hv] at hh
  apply mul_left_cancel₀ (pow_ne_zero 4 h.unit)
  linear_combination -hh

theorem base (ha : A.natDegree = 6) (hd : R.degree < 6) (hv : R.coeff 5 = v*u^2)
    (hr : A ∣ C w*B-R) : v = w*(3*a^2*u/4) := by
  have he := h.compare_rem ha hd hv (j := 0) (w := w) (by simpa using hr)
    (by simpa using base_identity a : six (C a) ∣ X^0*nine (C a)-remBase a) (by
      intro k hk
      simp only [remBase,coeff_add,coeff_C_mul_X_pow]
      split_ifs <;> first | omega | ring)
  simp only [remBase,coeff_add,coeff_C_mul_X_pow] at he
  norm_num at he
  linear_combination he/32

theorem next (ha : A.natDegree = 6) (hd : R.degree < 6) (hv : R.coeff 5 = v*u^2)
    (hr : A ∣ C w*X^2*B-R) : v = w*(-3*a^3*u/8) := by
  have he := h.compare_rem ha hd hv hr (quadratic_identity a) (by
    intro k hk
    simp only [remQuadratic,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring)
  simp only [remQuadratic,coeff_add,coeff_C_mul_X_pow] at he
  norm_num at he
  linear_combination he/32

end EndScale
end J2.Twenty345
