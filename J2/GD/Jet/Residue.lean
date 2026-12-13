module

public import J2.GD.Reflection
public import J2.GD.Jet.Agree
public import J2.Poles.SquareLaw

/-! # Reading a fractional-power coefficient from a weighted residue -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {A B R f g l : Polynomial K} {u v : K}
  {m n b d r s q p j : ℕ}

namespace Reflected

theorem shift (hf : Reflected b m A u f) (ha : A.natDegree ≤ m) (w : ℕ) :
    Reflected b (w+m) (X^w*A) u f := by
  refine ⟨hf.base,hf.low.trans (Nat.le_add_left ..),?_⟩
  rw [reflect_mul _ _ (show (X^w:Polynomial K).natDegree ≤ w by simp) ha,reflect_monomial,revAt_le le_rfl,
    Nat.sub_self,pow_zero,one_mul,hf.eqn]

theorem pow (hf : Reflected b m A u f) (ha : A.natDegree ≤ m) (p : ℕ) :
    Reflected b (p*m) (A^p) (u^p) (f^p) := by
  refine ⟨by rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf.base,one_pow],
    by rw [natDegree_pow,mul_assoc]; exact Nat.mul_le_mul_left _ hf.low,?_⟩
  induction p with
  | zero =>
    simp only [zero_mul,pow_zero,map_one,one_mul]
    simp
  | succ p ih =>
    have hd : (A^p).natDegree ≤ p*m := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ ha
    rw [Nat.succ_mul,pow_succ,reflect_mul _ _ hd ha,ih,hf.eqn,pow_succ,pow_succ,
      map_mul,map_mul,mul_mul_mul_comm]

/-- The negative first power in the quotient has index d after reversal.
If it vanishes in the ordinary remainder then the same term vanishes in
any sufficiently long jet of the quotient of the two compressed rows. -/
theorem residue_zero (hf : Reflected b m A u f) (hg : Reflected b n B v g)
    (hv : v ≠ 0) (ha : A.natDegree = m) (hb : B.natDegree = n)
    (hm : 0 < m) (ht : m+b*d = n+1) (hp : 0 < b) (hd : 0 < d)
    (hR : R.degree < m) (hr : R.coeff (m-1) = 0) (hdiv : A ∣ B-R)
    (hj : Agree (d+1) g (f*l)) : l.coeff d = 0 := by
  obtain ⟨T,hT⟩ := hdiv
  have hd' := Nat.mul_pos hp hd
  have ht' : m+(b*d-1) = n := by omega
  have hT' := Poles.Square.quotient_bound ha hm (hb.trans ht'.symm) hR hT
  have he := congrArg (reflect n) hT
  rw [reflect_sub,hg.eqn,← ht',reflect_mul _ _ ha.le hT',hf.eqn] at he
  have hr' : X^(b*d+1) ∣ reflect n R := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_reflect,revAt_le (by omega)]
    rcases eq_or_lt_of_le (show m-1 ≤ n-i by omega) with h|h
    · exact h ▸ hr
    exact (degree_lt_iff_coeff_zero R m).mp hR _ (by omega)
  have hx := map_dvd (expand K b) (show X^(d+1) ∣ g-f*l from hj)
  rw [map_pow,expand_X,← pow_mul,map_sub,map_mul] at hx
  have hn : (expand K b f).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_expand hp,ite_eq_left (dvd_zero _),Nat.zero_div,hf.base]
    exact one_ne_zero
  have hh : X^(b*d+1) ∣ C v*expand K b l-C u*reflect (b*d-1) T := by
    rw [← xpow_cancel hn,show expand K b f*(C v*expand K b l-C u*reflect (b*d-1) T) =
      reflect n R-C v*(expand K b g-expand K b f*expand K b l) by
        rw [ht'] at he
        linear_combination he]
    exact dvd_sub hr' (dvd_mul_of_dvd_right
      ((pow_dvd_pow X (by rw [Nat.mul_add]; omega : b*d+1 ≤ b*(d+1))).trans hx) _)
  have hz := X_pow_dvd_iff.mp hh (d*b) (by rw [Nat.mul_comm]; omega)
  have hl : (reflect (b*d-1) T).natDegree < d*b := by
    rw [Nat.mul_comm d b]
    exact natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_expand_mul hp,coeff_eq_zero_of_natDegree_lt hl,
    mul_zero,sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hv

end Reflected

variable [CharZero K]

/-- Compatibility of a pure corner and the ratio of two powers. -/
theorem Jet.quotient {e : ℕ} (h : Jet s r q f g) (hl : Jet e r q f l)
    (he : s*p = r*j+e) : Agree q (g^p) (f^j*l) := by
  have hg : Jet (s*p) r q f (g^p) := by
    refine ⟨h.den,h.base,by rw [eval_pow,h.value,one_pow],?_⟩
    rw [← pow_mul,Nat.mul_comm p,pow_mul,pow_mul]
    exact h.congr.pow p
  have ht : Jet (s*p) r q f (f^j*l) := by
    refine ⟨h.den,h.base,by rw [eval_mul,eval_pow,h.base,hl.value,one_pow,one_mul],?_⟩
    rw [mul_pow,he,pow_add,← pow_mul,Nat.mul_comm j]
    exact (Agree.refl _).mul hl.congr
  exact (ht.compare hg.value).mp hg

end J2.GD
