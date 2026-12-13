module

public import J2.GD.Terminal
public import J2.GD.Jet.Coefficient

/-! # Amplitude of a residue with the larger row in the denominator -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R f g l : Polynomial K} {u L : K}
    {r s k b q d p j e : ℕ}

/-- Expansion of a quotient in the other direction. -/
theorem Jet.inverse_quotient (h : Jet s r q f g) (hl : Jet e r q f l)
    (he : r*p = s*j+e) : Agree q (f^p) (g^j*l) := by
  have hg : Jet (r*p) r q f (g^j*l) := by
    refine ⟨h.den,h.base,by rw [eval_mul,eval_pow,h.value,hl.value,one_pow,one_mul],?_⟩
    rw [mul_pow,← pow_mul,Nat.mul_comm j,pow_mul,he,pow_add,pow_mul f]
    exact (h.congr.pow j).mul hl.congr
  have ht : Jet (r*p) r q f (f^p) := by
    refine ⟨h.den,h.base,by rw [eval_pow,h.base,one_pow],?_⟩
    rw [← pow_mul,Nat.mul_comm p]
    exact Agree.refl _
  exact (hg.compare ht.value).mp ht

variable (h : Terminal r s k b q A B f g u L)
include h

theorem Terminal.swapped_coeff (hs : 0 < s) (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : r*p = s*j+e) (ht : j*(s*k)+b*d = p*(r*k)+1)
    (hR : R.degree < ↑(j*(s*k):ℕ)) (hdiv : B^j ∣ A^p-R)
    (hl : Jet e r (d+1) f l) : (u^r)^p*l.coeff d = R.coeff (j*(s*k)-1) := by
  exact (h.large.pow h.db.le j).residue_coeff (h.small.pow h.da.le p)
    (by rw [natDegree_pow,h.db]) (by rw [natDegree_pow,h.da])
    (Nat.mul_pos hj (Nat.mul_pos hs h.kp)) ht h.bp hd hR hdiv
    ((h.jet.lower hq).inverse_quotient hl he)

/-- The source determines the product of the last compressed coefficients. -/
theorem Terminal.high {i t : ℕ} (h₁ : f.natDegree ≤ i) (h₂ : g.natDegree ≤ t)
    (hd : i+t = q) (he : b*q+1 = r*k+s*k) :
    ((s:K)*i-r*t)*f.coeff i*g.coeff t = L/(u^r*u^s*b) := by
  have hn := h.small.bracket h.large (pow_ne_zero _ h.unit) (pow_ne_zero _ h.unit) h.bp
    h.da.le h.db.le (by ring : s*(r*k) = r*(s*k)) he h.eqn
  obtain ⟨a,ha,ha'⟩ := h.bracket
  have hw := theta_le s r f g
  rw [ha',natDegree_C_mul ha,natDegree_X_pow] at hw
  have hi : f.natDegree = i := by omega
  have ht : g.natDegree = t := by omega
  have hx := theta_top s r f g
  rw [hn,hi,ht,hd,coeff_C_mul,coeff_X_pow_self,mul_one] at hx
  rw [← hi,← ht,coeff_natDegree,coeff_natDegree,hi,ht]
  exact hx.symm

end J2.GD
