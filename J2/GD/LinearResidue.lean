module

public import J2.GD.Terminal

/-! # Nonintegral powers at a linear terminal corner -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B f g R : Polynomial K} {L : K}
  {m n r s b q k i p j w d e : ℕ}

theorem Jet.linear_nonzero (h : Jet m n q f g) (hf : f.natDegree = 1)
    (hm : ¬ n ∣ m) (hi : i < q) : g.coeff i ≠ 0 := by
  have ha : f.coeff 1 ≠ 0 := by
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz,natDegree_zero] at hf; omega)
  induction i with
  | zero => rw [coeff_zero_eq_eval_zero,h.value]; exact one_ne_zero
  | succ i ih =>
    have he := h.recurrence _ hi
    rw [Finset.sum_eq_single 0] at he
    · simp only [Nat.cast_zero,zero_add,Nat.cast_succ,Nat.add_sub_cancel,mul_one] at he
      have hn : (m:K)+n-n*(i+1) ≠ 0 := by
        intro hz
        apply hm
        refine ⟨i,?_⟩
        exact_mod_cast (show (m:K) = n*i by linear_combination hz)
      intro hz
      rw [hz,mul_zero] at he
      exact mul_ne_zero (mul_ne_zero hn ha) (ih (by omega)) he.symm
    · intro t _ ht
      rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < t+1 by omega),mul_zero,zero_mul]
    · simp

/-- For a linear compressed corner, every aligned nonintegral power has a
nonzero residue, even with independent leading constants on the two rows. -/
theorem linear_residue (ha : A.natDegree = r*k) (hb : B.natDegree = s*k)
    (hA : ∀ i ≤ r*k, ¬ b ∣ r*k-i → A.coeff i = 0)
    (hB : ∀ i ≤ s*k, ¬ b ∣ s*k-i → B.coeff i = 0)
    (h : r*A*derivative B-s*derivative A*B = C L) (hL : L ≠ 0)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hbp : 0 < b)
    (hm : r*k < 2*b) (h₀ : b*q+1 = r*k+s*k) (h₁ : s*k < q*b)
    (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : s*p = r*j+e) (hne : ¬ r ∣ e) (ht : j*(r*k)+b*d = w+p*(s*k)+1)
    (hR : R.degree < ↑(j*(r*k):ℕ)) (hdiv : A^j ∣ X^w*B^p-R) :
    R.coeff (j*(r*k)-1) ≠ 0 := by
  have hpa := Nat.mul_pos hr hk
  have hpb := Nat.mul_pos hs hk
  have hB' : B ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hb; omega
  have hu : A.coeff (r*k) ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; rw [hz,natDegree_zero] at ha; omega)
  have hv : B.coeff (s*k) ≠ 0 := by rw [← hb,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hB'
  obtain ⟨f,hf⟩ := reflected hbp ha.le hu rfl hA
  obtain ⟨g,hg⟩ := reflected hbp hb.le hv rfl hB
  have hx := hf.bracket hg hu hv hbp ha.le hb.le (by ring : s*(r*k) = r*(s*k)) h₀ h
  have hl := div_ne_zero hL (mul_ne_zero (mul_ne_zero hu hv) (Nat.cast_ne_zero.mpr hbp.ne'))
  have h₂ : g.natDegree < q := Nat.lt_of_mul_lt_mul_right (hg.low.trans_lt h₁)
  have h₃ : f.natDegree = 1 := by
    have hw := theta_le s r f g
    rw [hx,natDegree_C_mul hl,natDegree_X_pow] at hw
    have := Nat.lt_of_mul_lt_mul_right (hf.low.trans_lt hm)
    omega
  have hj' : Jet s r q f g := by
    refine (jet_iff hr (by rw [← coeff_zero_eq_eval_zero,hf.base])
      (by rw [← coeff_zero_eq_eval_zero,hg.base])).mpr ?_
    rw [hx]
    exact dvd_mul_left _ _
  obtain ⟨l,hl⟩ := jet_exists e (d+1) hr hj'.base
  have hb' : (B^p).natDegree = p*(s*k) := by rw [natDegree_pow,hb]
  intro hz
  apply hl.linear_nonzero h₃ hne (Nat.lt_succ_self d)
  exact (hf.pow ha.le j).residue_zero ((hg.pow hb.le p).shift hb'.le w)
    (pow_ne_zero _ hv) (by rw [natDegree_pow,ha])
    (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hB'),natDegree_X_pow,hb'])
    (Nat.mul_pos hj hpa) ht hbp hd hR hz hdiv ((hj'.lower hq).quotient hl he)

end J2.GD
