module

public import J2.Eightfold.Radial
public import J2.Cover.Orbit

/-! # Turning cancellation of two residues into an endpoint condition -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial TwoRoots

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : K} {f S : Polynomial K} {m n : ℕ}

/-- A simple root rules out a third octuple even at height 24. -/
theorem opposite_pair (h : Clock 2 3 f S 1) (hf : f.Monic) (hd : f.natDegree = 16+m)
    (hdm : m ≤ 8) (hn : m+3*n=26) (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hne : a ≠ b) (ha : f.rootMultiplicity a = 8) (hb : f.rootMultiplicity b = 8)
    (hc : Angle.Opposite (amplitude f 8 a) (amplitude f 8 b)) :
    ∃ M G : Polynomial K, Chart m n M G ∧ Angle.Opposite (M.coeff m) 1 := by
  let H := (X-C a)*(X-C b)
  have hm : H.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have dh : H.natDegree = 2 := by
    rw [show H = _ from rfl,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hdv : H^8 ∣ f := by
    have hco := Residue.coprime_linear (z := a) (v := X-C b) (by simp [sub_ne_zero.mpr hne])
    rw [show H = _ from rfl,mul_pow]
    exact hco.pow.mul_dvd ((le_rootMultiplicity_iff hf.ne_zero).mp ha.ge)
      ((le_rootMultiplicity_iff hf.ne_zero).mp hb.ge)
  obtain ⟨Q,hQ⟩ := hdv
  have hq := (hm.pow 8).of_mul_monic_left (show (_*Q).Monic by rwa [← hQ])
  have dq : Q.natDegree = m := by
    rw [hQ,(hm.pow _).natDegree_mul hq,natDegree_pow,dh] at hd
    omega
  have ht (t : K) : f.rootMultiplicity t = 8*H.rootMultiplicity t+Q.rootMultiplicity t := by
    rw [hQ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hm.ne_zero) hq.ne_zero),
      order_pow hm.ne_zero]
  have hl : ∀ t : K, Q.rootMultiplicity t ≤ 1 := by
    have he := ht 0
    intro t
    by_cases hu : t = 0
    · subst t; omega
    have := Cover.two_orders hq.ne_zero hu
    have hw := ht t
    rcases ho t with hw|hw <;> omega
  obtain ⟨hx,G,hg⟩ := from_pair h hq.ne_zero dq hn hQ (by
    intro t; rcases ho t with hu|hu <;> omega) hl
  have h₁ : f = (X-C a)^8*((X-C b)^8*Q) := by rw [hQ,show H = _ from rfl,mul_pow,mul_assoc]
  have h₂ : f = (X-C b)^8*((X-C a)^8*Q) := by rw [h₁,mul_left_comm]
  rw [amplitude_factor h₁,amplitude_factor h₂,eval_mul,eval_mul,eval_pow,eval_pow,eval_sub,
    eval_sub,eval_X,eval_X,eval_C,eval_C,← neg_sub a b,neg_pow,show (-1:K)^8 = 1 by norm_num,
    one_mul] at hc
  refine ⟨_,_,hg,?_⟩
  rw [coeff_C_mul,binary.top a b dq.le]
  have hc' := Angle.Opposite.scale hc (pow_ne_zero _ (sub_ne_zero.mpr hne))
  apply Angle.Opposite.scale (z := Q.eval a) _ hx
  rw [mul_one,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  have he : (((-1:K)^m)*Q.eval b)^2 = Q.eval b^2 := by
    rw [mul_pow,← pow_mul,mul_comm m, pow_mul,neg_sq,one_pow,one_pow,one_mul]
  unfold Angle.Opposite at *
  rw [he]
  linear_combination hc'

end J2.Eightfold.Mother
