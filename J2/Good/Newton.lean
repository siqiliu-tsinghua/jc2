module

public import J2.GD.Jet.Theta
public import J2.Good.Dilation

/-! # A denominator-free comparison of normalized jets

Use a fixed inverse of n in the coefficient ring. Each iteration is
polynomial, so the same list of coefficients computes the required jet
both before and after reduction, even when the truncation exceeds p.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K : Type*} [Field K] {m n q : ℕ} {f g : Polynomial K}

theorem jet_dilate (h : GD.Jet m n q f g) (d : K) :
    GD.Jet m n q (dilate d f) (dilate d g) := by
  have hv (P : Polynomial K) (he : P.eval 0 = 1) : (dilate d P).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_dilate,coeff_zero_eq_eval_zero,he,pow_zero,mul_one]
  refine ⟨h.den,hv f h.base,hv g h.value,?_⟩
  have hd := map_dvd (dilate d) h.agree
  rw [map_pow,dilate_X,mul_pow,map_sub,map_pow,map_pow] at hd
  exact (dvd_mul_left _ _).trans hd

theorem power_diff (hf : f.eval 0 = 1) (hg : g.eval 0 = 1) (n : ℕ) :
    ∃ u : Polynomial K, u.eval 0 = ↑n ∧ f^n-g^n = u*(f-g) := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨f*u+g^n,by simp [hf,hg,hu],?_⟩
    rw [pow_succ,pow_succ]
    linear_combination f*he

def approx {R : Type*} [CommRing R] (m n : ℕ) (b : R) (F : Polynomial R) : ℕ → Polynomial R
  | 0 => 1
  | i+1 =>
    let H := approx m n b F i
    H+C b*(F^m-H^n)

theorem approx_coeff {R : Type*} [CommRing R] (φ : R →+* K) (F : Polynomial R)
    {b : R} (hb : (n:R)*b = 1) (h : GD.Jet m n q (F.map φ) g)
    (i : ℕ) (hi : i < q) :
    φ ((approx m n b F q).coeff i) = g.coeff i := by
  let H (j : ℕ) := (approx m n b F j).map φ
  have step (j : ℕ) : H (j+1) = H j+C (φ b)*((F.map φ)^m-H j^n) := by
    simp only [H,approx,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,map_C]
  have hv (j : ℕ) : (H j).eval 0 = 1 := by
    induction j with
    | zero => simp [H,approx]
    | succ j ih => rw [step]; simp [h.base,ih]
  have hu := congrArg φ hb
  rw [map_mul,map_natCast,map_one] at hu
  have hd (j : ℕ) (hj : j ≤ q) : X^j ∣ H j-g := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨u,hu',he⟩ := power_diff (hv j) h.value n
      have hx : X ∣ 1-C (φ b)*u := by
        rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_one,eval_mul,eval_C,
          hu',mul_comm,hu,sub_self]
      have hd' := mul_dvd_mul hx (ih (by omega))
      rw [← pow_succ'] at hd'
      have he' : H (j+1)-g = (1-C (φ b)*u)*(H j-g)-C (φ b)*(g^n-(F.map φ)^m) := by
        rw [step]
        linear_combination -C (φ b)*he
      rw [he']
      exact dvd_sub hd' (dvd_mul_of_dvd_right ((pow_dvd_pow X hj).trans h.agree) _)
  rw [← coeff_map]
  exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp (hd q le_rfl) i hi)

theorem binomial {p i j t : ℕ} [Fact p.Prime] [CharP K p]
    (hn : 0 < n) (he : j*n = i*m+p*t) (hq : q ≤ p) :
    GD.Jet m n q ((1+X : Polynomial K)^i) ((1+X)^j) := by
  refine ⟨hn,by simp,by simp,?_⟩
  rw [← pow_mul,← pow_mul,he,pow_add,pow_mul _ p t,add_pow_char _ _ p,one_pow]
  have hd : (X:Polynomial K)^p ∣ (1+X^p)^t-1 := by
    simpa using sub_dvd_pow_sub_pow (1+(X:Polynomial K)^p) 1 t
  rw [← mul_sub_one]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow X hq).trans hd) _

end J2.Good
