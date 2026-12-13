module

public import J2.GD.Jet.Residue
public import J2.Poles.Angle

/-! # Fractional powers read from an arbitrary terminal angle -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {A B R f g l : Polynomial K} {u L : K}
  {r s k b q d p j w e : ℕ}

/-- A terminal source, together with its reversed and compressed polynomials.
The reflected equalities retain the amplitudes of the actual rows. -/
structure GD.Terminal (r s k b q : ℕ) (A B f g : Polynomial K) (u L : K) : Prop
    extends EndForm r s k b A B u L where
  rp : 0 < r
  kp : 0 < k
  bp : 0 < b
  unit : u ≠ 0
  small : GD.Reflected b (r*k) A (u^r) f
  large : GD.Reflected b (s*k) B (u^s) g
  bracket : ∃ a : K, a ≠ 0 ∧ GD.theta s r f g = C a * X^q

variable [CharZero K]

theorem EndForm.compress (h : EndForm r s k b A B u L) (hL : L ≠ 0)
    (hr : 0 < r) (hk : 0 < k) (hb : 0 < b) (he : b*q+1 = r*k+s*k) :
    ∃ f g, GD.Terminal r s k b q A B f g u L := by
  have hu : u ≠ 0 := by
    intro hz
    have hn : A ≠ 0 := by
      intro ha
      have hd := h.da
      rw [ha,natDegree_zero] at hd
      exact (Nat.mul_pos hr hk).ne hd
    have hd := h.leadA
    rw [hz,zero_pow hr.ne',← h.da,coeff_natDegree] at hd
    exact leadingCoeff_ne_zero.mpr hn hd
  have ha := pow_ne_zero r hu
  have hc := pow_ne_zero s hu
  obtain ⟨f,hf⟩ := GD.reflected hb h.da.le ha h.leadA h.first
  obtain ⟨g,hg⟩ := GD.reflected hb h.db.le hc h.leadB h.second
  have hh := hf.bracket hg ha hc hb h.da.le h.db.le
    (by ring : s*(r*k) = r*(s*k)) he h.eqn
  exact ⟨f,g,h,hr,hk,hb,hu,hf,hg,_,div_ne_zero hL
    (mul_ne_zero (mul_ne_zero ha hc) (Nat.cast_ne_zero.mpr hb.ne')),hh⟩

namespace GD.Terminal

variable (h : Terminal r s k b q A B f g u L)
include h

theorem jet : Jet s r q f g := by
  obtain ⟨a,_,ha⟩ := h.bracket
  apply (jet_iff h.rp (by rw [← coeff_zero_eq_eval_zero,h.small.base])
    (by rw [← coeff_zero_eq_eval_zero,h.large.base])).mpr
  rw [ha]
  exact dvd_mul_left _ _

/-- A zero residue of Xʷ Bᵖ/Aʲ forces a missing coefficient in the jet
of exponent (sp-rj)/r. This also applies to a nontrivial denominator power. -/
theorem missing (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : s*p = r*j+e) (ht : j*(r*k)+b*d = w+p*(s*k)+1)
    (hR : R.degree < ↑(j*(r*k):ℕ)) (hr : R.coeff (j*(r*k)-1) = 0)
    (hdiv : A^j ∣ X^w*B^p-R) (hl : Jet e r (d+1) f l) : l.coeff d = 0 := by
  have hb : (B^p).natDegree = p*(s*k) := by rw [natDegree_pow,h.db]
  have h₁ := h.small.pow h.da.le j
  have h₂ := (h.large.pow h.db.le p).shift hb.le w
  have hn : B^p ≠ 0 := pow_ne_zero _ (by
    intro he
    exact pow_ne_zero s h.unit (h.leadB.symm.trans (by rw [he,coeff_zero])))
  refine h₁.residue_zero h₂ (pow_ne_zero _ (pow_ne_zero _ h.unit))
    (by rw [natDegree_pow,h.da]) (by rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,
      natDegree_X_pow,hb]) (Nat.mul_pos hj (Nat.mul_pos h.rp h.kp)) ht h.bp hd hR hr hdiv ?_
  exact (h.jet.lower hq).quotient hl he

end GD.Terminal

end J2
