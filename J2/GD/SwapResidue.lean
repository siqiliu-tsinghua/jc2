module

public import J2.GD.Terminal

/-! # Reading a terminal jet with interchanged numerator and denominator -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R f g l : Polynomial K} {u L : K}
    {r s k b q d p j w e : ℕ}

theorem Jet.swapped (h : Jet s r q f g) (hl : Jet e r q f l)
    (he : r*p = s*j+e) : Agree q (f^p) (g^j*l) := by
  have hg : Jet (r*p) r q f (f^p) := by
    refine ⟨h.den,h.base,by rw [eval_pow,h.base,one_pow],?_⟩
    rw [← pow_mul,Nat.mul_comm p,sub_self]
    exact dvd_zero _
  have ht : Jet (r*p) r q f (g^j*l) := by
    refine ⟨h.den,h.base,by rw [eval_mul,eval_pow,h.value,hl.value,one_pow,one_mul],?_⟩
    rw [mul_pow,he,pow_add,← pow_mul,Nat.mul_comm j,pow_mul,pow_mul]
    exact (h.congr.pow j).mul hl.congr
  exact (ht.compare hg.value).mp hg

/-- Use the small angular polynomial for the jet even when it occurs in the numerator. -/
theorem Terminal.swap_missing (h : Terminal r s k b q A B f g u L)
    (hs : 0 < s) (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : r*p = s*j+e) (ht : j*(s*k)+b*d = w+p*(r*k)+1)
    (hR : R.degree < ↑(j*(s*k):ℕ)) (hr : R.coeff (j*(s*k)-1) = 0)
    (hdiv : B^j ∣ X^w*A^p-R) (hl : Jet e r (d+1) f l) : l.coeff d = 0 := by
  have ha : (A^p).natDegree = p*(r*k) := by rw [natDegree_pow,h.da]
  have h₁ := h.large.pow h.db.le j
  have h₂ := (h.small.pow h.da.le p).shift ha.le w
  have hn : A^p ≠ 0 := pow_ne_zero _ (by
    intro he
    exact pow_ne_zero r h.unit (h.leadA.symm.trans (by rw [he,coeff_zero])))
  refine h₁.residue_zero h₂ (pow_ne_zero _ (pow_ne_zero _ h.unit))
    (by rw [natDegree_pow,h.db]) (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,
      natDegree_X_pow,ha]) (Nat.mul_pos hj (Nat.mul_pos hs h.kp)) ht h.bp hd hR hr hdiv ?_
  exact (h.jet.lower hq).swapped hl he

end J2.GD
