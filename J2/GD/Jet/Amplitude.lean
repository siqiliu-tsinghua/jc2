module

public import J2.GD.Terminal
public import J2.Residue.Amplitude

/-! # Exact amplitudes of reversed polynomial quotients -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD

variable {K : Type*} [Field K] {A B R f g l : K[X]} {u v z : K}
    {m n d b r s k q p j w : ℕ}

/-- Reverse a rational principal part. The numerator may have smaller
degree than the prescribed window, including the zero polynomial. -/
theorem Residue.Amplitude.read (h : Amplitude A B z)
    (ha : A.natDegree = m) (hb : B.natDegree ≤ n) (hm : 0 < m) (hd : 0 < d)
    (ht : m+d = n+1) (hj : Agree (d+1) (Polynomial.reflect n B) (Polynomial.reflect m A*l)) :
    z = l.coeff d := by
  obtain ⟨R,hr,he,T,hT⟩ := h
  rw [ha] at hr he
  have hA : A ≠ 0 := by intro hz; rw [hz,natDegree_zero] at ha; omega
  have h₀ : (Polynomial.reflect m A).coeff 0 = A.leadingCoeff := by
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_zero,← ha,coeff_natDegree]
  have hv : (Polynomial.reflect m A).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,h₀]
    exact leadingCoeff_ne_zero.mpr hA
  have ht' : m+(d-1) = n := by omega
  have hu : T.natDegree ≤ d-1 := by
    by_cases h : T = 0
    · simp [h]
    have hh := natDegree_sub_le B R
    rw [hT,natDegree_mul hA h] at hh
    omega
  have hh : Polynomial.reflect n B-Polynomial.reflect n R = Polynomial.reflect m A*Polynomial.reflect (d-1) T := by
    have h' := congrArg (Polynomial.reflect n) hT
    rwa [reflect_sub,← ht',Polynomial.reflect_mul _ _ ha.le hu,ht'] at h'
  have hz : Agree (d+1) (Polynomial.reflect n R) (Polynomial.reflect m A * (C z*X^d)) := by
    apply Agree.of_coeff
    intro i hi
    rw [coeff_reflect,revAt_le (by omega),← mul_assoc,coeff_mul_X_pow']
    split
    · have hi' : i = d := by omega
      rw [hi',Nat.sub_self,show n-d = m-1 by omega,he,coeff_mul_C,h₀,mul_comm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have he' : Agree (d+1) l (Polynomial.reflect (d-1) T+C z*X^d) := by
    rw [Agree,← xpow_cancel hv,mul_sub,mul_add,← hh,
      show Polynomial.reflect m A*l-(Polynomial.reflect n B-Polynomial.reflect n R+Polynomial.reflect m A*(C z*X^d)) =
        (Polynomial.reflect m A*l-Polynomial.reflect n B)+(Polynomial.reflect n R-Polynomial.reflect m A*(C z*X^d)) by ring]
    exact dvd_add hj.symm hz
  have hl : (Polynomial.reflect (d-1) T).natDegree < d :=
    natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  rw [he'.coeff (by omega : d < d+1),coeff_add,coeff_eq_zero_of_natDegree_lt hl,
    coeff_C_mul,coeff_X_pow_self,mul_one,zero_add]

theorem Residue.Amplitude.compressed (h : Amplitude A B z)
    (ha : A.natDegree = m) (hb : B.natDegree ≤ n) (hm : 0 < m) (hd : 0 < d)
    (ht : m+b*d = n+1) (hp : 0 < b) (hu : u ≠ 0)
    (hf : Polynomial.reflect m A = C u*expand K b f)
    (hg : Polynomial.reflect n B = C v*expand K b g)
    (hj : Agree (d+1) g (f*l)) : z = v/u*l.coeff d := by
  have hx := map_dvd (expand K b) (show X^(d+1) ∣ g-f*l from hj)
  rw [map_pow,expand_X,← pow_mul,map_sub,map_mul] at hx
  have hl : Agree (b*d+1) (Polynomial.reflect n B)
      (Polynomial.reflect m A*(C (v/u)*expand K b l)) := by
    rw [Agree,hf,hg,show C u*expand K b f*(C (v/u)*expand K b l) =
      C v*(expand K b f*expand K b l) by
        rw [mul_mul_mul_comm,← map_mul,mul_div_cancel₀ _ hu],← mul_sub]
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow X (by rw [Nat.mul_add]; omega : b*d+1 ≤ b*(d+1))).trans hx) _
  rw [h.read ha hb hm (Nat.mul_pos hp hd) ht hl,coeff_C_mul,Nat.mul_comm b d,coeff_expand_mul hp]

theorem GD.Terminal.amplitude [CharZero K] {L : K}
    (h : Terminal r s k b q A B f g u L) {e : ℕ}
    (hj : 0 < j) (hd : 0 < d) (hq : d < q)
    (he : s*p = r*j+e) (ht : j*(r*k)+b*d = w+p*(s*k)+1)
    (hz : Residue.Amplitude (A^j) (X^w*B^p) z)
    (hl : Jet e r (d+1) f l) : z = (u^s)^p/(u^r)^j*l.coeff d := by
  have h₁ := h.small.pow h.da.le j
  have hb : (B^p).natDegree = p*(s*k) := by rw [natDegree_pow,h.db]
  have h₂ := (h.large.pow h.db.le p).shift hb.le w
  exact hz.compressed (by rw [natDegree_pow,h.da])
    (natDegree_mul_le.trans (by rw [natDegree_X_pow,hb])) (Nat.mul_pos hj (Nat.mul_pos h.rp h.kp))
    hd ht h.bp (pow_ne_zero _ (pow_ne_zero _ h.unit)) h₁.eqn h₂.eqn
    ((h.jet.lower hq).quotient hl he)

end J2
