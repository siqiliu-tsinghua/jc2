module

public import J2.GD.LinearResidue
public import J2.GD.Jet.Support
public import J2.GD.Jet.Quadratic

/-! # First residue for a quadratic compressed corner -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {L : K}
  {r s b q k p j w e : ℕ}

/-- An odd terminal source forces the first moment of every positive
fractional power to be nonzero when the compressed row has degree at most two. -/
theorem quadratic_first_residue (ha : A.natDegree = r*k) (hb : B.natDegree = s*k)
    (hA : ∀ i ≤ r*k, ¬ b ∣ r*k-i → A.coeff i = 0)
    (hB : ∀ i ≤ s*k, ¬ b ∣ s*k-i → B.coeff i = 0)
    (h : r*A*derivative B-s*derivative A*B = C L) (hL : L ≠ 0)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hbp : 0 < b)
    (hm : r*k < 3*b) (h₀ : b*q+1 = r*k+s*k) (h₁ : s*k < q*b)
    (hj : 0 < j) (hd : ¬ 2 ∣ q) (hq : 1 < q)
    (he : s*p = r*j+e) (hne : 0 < e) (ht : j*(r*k)+b*1 = w+p*(s*k)+1)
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
  have h₃ : f.coeff 1 ≠ 0 := by
    have := Nat.lt_of_mul_lt_mul_right (hf.low.trans_lt hm)
    exact quadratic_source hl hr hf.base hg.base h₂ hx (by omega) hd
  have hj' : Jet s r q f g := by
    refine (jet_iff hr (by rw [← coeff_zero_eq_eval_zero,hf.base])
      (by rw [← coeff_zero_eq_eval_zero,hg.base])).mpr ?_
    rw [hx]
    exact dvd_mul_left _ _
  obtain ⟨l,hl⟩ := jet_exists e (1+1) hr hj'.base
  have hb' : (B^p).natDegree = p*(s*k) := by rw [natDegree_pow,hb]
  intro hz
  have hcoeff := hl.first_coeff (by decide)
  suffices hz' : l.coeff 1 = 0 by
    rw [hz',mul_zero] at hcoeff
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hne.ne') h₃ hcoeff.symm
  exact (hf.pow ha.le j).residue_zero ((hg.pow hb.le p).shift hb'.le w)
    (pow_ne_zero _ hv) (by rw [natDegree_pow,ha])
    (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hB'),natDegree_X_pow,hb'])
    (Nat.mul_pos hj hpa) ht hbp (by decide) hR hz hdiv ((hj'.lower hq).quotient hl he)

end J2.GD
