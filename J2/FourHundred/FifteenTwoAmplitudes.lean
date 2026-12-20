module

public import J2.FourHundred.FifteenTwoNormalize

/-! # The two coefficients at infinity of the terminal fractions -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

theorem sm_lead (b : K) : (sm b).natDegree = 6 ∧ (sm b).leadingCoeff = 1 := by
  have hu : (sm b).natDegree ≤ 6 := (natDegree_add_le ..).trans
    (max_le (term_deg ..) ((term_deg ..).trans (by decide)))
  have hc : (sm b).coeff 6 = 1 := by norm_num [sm,coeff_add,term_coeff]
  have he := hu.antisymm (le_natDegree_of_ne_zero (hc.trans_ne one_ne_zero))
  exact ⟨he,by rw [← coeff_natDegree,he,hc]⟩

theorem amplitude_of_lead (hd : A.natDegree = m) (hm : 0 < m) (hl : A.leadingCoeff = 1)
    (q : K[X]) (hh : ∀ i, m-1 ≤ i → (B-A*q).coeff i = if i = m-1 then v else 0) :
    Amplitude A B v := by
  refine ⟨B-A*q,?_,?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  · rw [hd]
    apply lt_of_le_of_lt (b:=m-1) _ (by omega)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hh i hi.le,ite_eq_right hi.ne']
  · rw [hd,hl,mul_one,hh _ le_rfl,ite_eq_left_iff.mpr (by simp)]

variable [CharZero K]

theorem primary (b : K) : Amplitude (sm b^2) (X*lg b) (b/2) := by
  obtain ⟨hd,hl⟩ := sm_lead b
  refine amplitude_of_lead (m:=12) (by rw [natDegree_pow,hd]) (by decide)
    (by rw [leadingCoeff_pow,hl,one_pow]) (term 4 1) ?_
  intro i hi
  rw [show (X:K[X]) = term 1 1 by simp [term]]
  simp only [sm,lg,pow_two,mul_add,add_mul,term_mul,coeff_sub,coeff_add,term_coeff]
  norm_num at hi ⊢
  split_ifs <;> first | omega | ring

def small7 (b k : K) := term 7 k+term 2 (k*b/22)
def large7 (b k c d : K) :=
  term 16 (5*k/2)+term 11 (85*k*b/22)+term 6 d+term 1 c

set_option maxHeartbeats 1500000 in
theorem secondary (b k c d : K) : Amplitude ((sm b^2)^2)
    (sm b^2*large7 b k c d-(sm b*small7 b k+small7 b k*sm b)*lg b) (-5*b*k/22) := by
  obtain ⟨hd,hl⟩ := sm_lead b
  refine amplitude_of_lead (m:=24) (by rw [natDegree_pow,natDegree_pow,hd]) (by decide)
    (by rw [leadingCoeff_pow,leadingCoeff_pow,hl,one_pow,one_pow]) (term 4 (k/2)) ?_
  intro i hi
  simp only [sm,lg,small7,large7,pow_two,mul_add,add_mul,term_mul,coeff_sub,coeff_add,term_coeff]
  norm_num at hi ⊢
  split_ifs <;> first | omega | ring

end J2.FourHundred.FifteenTwo.Jet
