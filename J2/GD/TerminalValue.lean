module

public import J2.GD.Terminal
public import J2.GD.Jet.Coefficient

/-! # Exact amplitudes of terminal fractional-power residues -/

@[expose] public section
noncomputable section
namespace J2.GD.Terminal
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R f g l : Polynomial K} {u L v : K}
    {r s k b q d p j w e : ℕ} (h : Terminal r s k b q A B f g u L)
include h

theorem coefficient (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : s*p = r*j+e) (ht : j*(r*k)+b*d = w+p*(s*k)+1)
    (hR : R.degree < ↑(j*(r*k):ℕ)) (hr : R.coeff (j*(r*k)-1) = v*(A^j).coeff (j*(r*k)))
    (hdiv : A^j ∣ X^w*B^p-R) (hl : Jet e r (d+1) f l) :
    (u^s)^p*l.coeff d = v*(u^r)^j := by
  have hb : (B^p).natDegree = p*(s*k) := by rw [natDegree_pow,h.db]
  have h₁ := h.small.pow h.da.le j
  have h₂ := (h.large.pow h.db.le p).shift hb.le w
  have hn : B^p ≠ 0 := pow_ne_zero _ (by
    intro he
    exact pow_ne_zero s h.unit (h.leadB.symm.trans (by rw [he,coeff_zero])))
  have ht' : (A^j).coeff (j*(r*k)) = (u^r)^j := by
    rw [← h.da,← natDegree_pow,coeff_natDegree,leadingCoeff_pow,← coeff_natDegree,h.da,h.leadA]
  rw [ht'] at hr
  refine Eq.trans (h₁.residue_coeff h₂
    (by rw [natDegree_pow,h.da]) (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,
      natDegree_X_pow,hb]) (Nat.mul_pos hj (Nat.mul_pos h.rp h.kp)) ht h.bp hd hR hdiv ?_) hr
  exact (h.jet.lower hq).quotient hl he

end J2.GD.Terminal
