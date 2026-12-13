module

public import J2.GD.Jet.Residue

/-! # Reading the amplitude of a residue from a compressed jet -/

@[expose] public section
noncomputable section
namespace J2.GD.Reflected
open Polynomial

variable {K : Type*} [Field K] {A B R f g l : Polynomial K} {u v : K} {m n b d : ℕ}

theorem residue_coeff (hf : Reflected b m A u f) (hg : Reflected b n B v g)
    (ha : A.natDegree = m) (hb : B.natDegree = n)
    (hm : 0 < m) (ht : m+b*d = n+1) (hp : 0 < b) (hd : 0 < d)
    (hR : R.degree < m) (hdiv : A ∣ B-R)
    (hj : Agree (d+1) g (f*l)) : v*l.coeff d = R.coeff (m-1) := by
  obtain ⟨T,hT⟩ := hdiv
  have hd' := Nat.mul_pos hp hd
  have ht' : m+(b*d-1) = n := by omega
  have hT' := Poles.Square.quotient_bound ha hm (hb.trans ht'.symm) hR hT
  have he := congrArg (reflect n) hT
  rw [reflect_sub,hg.eqn,← ht',reflect_mul _ _ ha.le hT',hf.eqn] at he
  have hr' : X^(b*d+1) ∣ reflect n R -
      expand K b f*(C (R.coeff (m-1))*X^(b*d)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_reflect,revAt_le (by omega),← mul_assoc,coeff_mul_X_pow']
    split
    · have he : i = b*d := by omega
      rw [he,Nat.sub_self,coeff_mul_C,coeff_expand hp,ite_eq_left (dvd_zero _),Nat.zero_div,
        hf.base,one_mul,show n-b*d = m-1 by omega,sub_self]
    rw [(degree_lt_iff_coeff_zero R m).mp hR _ (by omega),sub_self]
  have hx := map_dvd (expand K b) (show X^(d+1) ∣ g-f*l from hj)
  rw [map_pow,expand_X,← pow_mul,map_sub,map_mul] at hx
  have hn : (expand K b f).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_expand hp,ite_eq_left (dvd_zero _),Nat.zero_div,hf.base]
    exact one_ne_zero
  have hh : X^(b*d+1) ∣ C v*expand K b l-C u*reflect (b*d-1) T -
      C (R.coeff (m-1))*X^(b*d) := by
    rw [← xpow_cancel hn,show expand K b f*(C v*expand K b l-C u*reflect (b*d-1) T -
        C (R.coeff (m-1))*X^(b*d)) =
      (reflect n R-expand K b f*(C (R.coeff (m-1))*X^(b*d)))-C v*(expand K b g-expand K b f*expand K b l) by
        rw [ht'] at he
        linear_combination he]
    exact dvd_sub hr' (dvd_mul_of_dvd_right
      ((pow_dvd_pow X (by rw [Nat.mul_add]; omega : b*d+1 ≤ b*(d+1))).trans hx) _)
  have hz := X_pow_dvd_iff.mp hh (d*b) (by rw [Nat.mul_comm]; omega)
  have hl : (reflect (b*d-1) T).natDegree < d*b := by
    rw [Nat.mul_comm d b]
    exact natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_expand_mul hp,coeff_eq_zero_of_natDegree_lt hl,
    mul_zero,sub_zero,Nat.mul_comm d b,coeff_C_mul,coeff_X_pow_self,mul_one] at hz
  exact sub_eq_zero.mp hz

end J2.GD.Reflected
