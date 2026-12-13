module

public import J2.GD.Jet.Moments
public import J2.GD.Positive.Normalize

/-!
# Moments of any polynomial clock

For a clock of degree D > 1 the normalized polynomial S agrees with the
fractional power through degree D-2 at infinity. The first omitted term
is nonzero even when the original polynomial has a nonzero subleading term.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2
open GD

variable {K : Type*} [Field K] [CharZero K] {f S A B : Polynomial K} {c : K}
  {m n q j : ℕ}

omit [CharZero K] in
theorem Clock.normalize (h : Clock m n f S c) :
    Clock m n (unitLeading f) (unitLeading S) (S.leadingCoeff⁻¹*c) := by
  have hc := inv_ne_zero (leadingCoeff_ne_zero.mpr h.nonzero)
  have e := unit_clock h
  refine ⟨h.pos,h.den,e.nz,mul_ne_zero hc h.source,?_⟩
  rw [show unitLeading S = S*C (S.leadingCoeff⁻¹) from rfl,derivative_mul,derivative_C,map_mul]
  linear_combination C S.leadingCoeff⁻¹*e.eqn

theorem Clock.gap_degree (h : Clock m n f S c) (hf : f.Monic) (hs : S.Monic)
    (hd : 0 < f.natDegree) (hh : 1 < S.natDegree) :
    S^n-f^m ≠ 0 ∧ (S^n-f^m).natDegree = (n-1)*S.natDegree+1 := by
  have he := theta_power f S m h.den
  rw [(clock_equation h.pos h.den h.nz h.source).mp h] at he
  have hp := pow_ne_zero (n-1) h.nonzero
  have ht := mul_ne_zero (C_ne_zero.mpr h.source) h.nz
  have hn : S^n-f^m ≠ 0 := by
    intro hz
    rw [hz,theta_eq] at he
    exact mul_ne_zero hp (mul_ne_zero X_ne_zero ht) (by simpa using he.symm)
  have hl := monic_difference (hf.pow m) (hs.pow n)
    (by rw [natDegree_pow,natDegree_pow,h.degree hd hh]) hn
  rw [natDegree_pow] at hl
  have hx := (theta_degree (m := m) (n := 1) h.nz hn (by rw [one_mul]; exact hl.ne')).2
  rw [he,natDegree_mul hp (mul_ne_zero X_ne_zero ht),natDegree_pow,
    natDegree_X_mul ht,natDegree_C_mul h.source] at hx
  exact ⟨hn,by omega⟩

theorem Clock.jet (h : Clock m n f S c) (hf : f.Monic) (hs : S.Monic)
    (hd : 0 < f.natDegree) (hh : 1 < S.natDegree) :
    Jet m n (S.natDegree-1) f.reverse S.reverse := by
  have hr := h.degree hd hh
  have hg := (h.gap_degree hf hs hd hh).2
  rw [Nat.sub_mul,one_mul] at hg
  refine ⟨h.den,reverse_origin hf,reverse_origin hs,?_⟩
  rw [← reverse_pow,← reverse_pow]
  apply X_pow_dvd_iff.mpr
  intro i hi
  have h₀ := Nat.le_mul_of_pos_left S.natDegree h.den
  rw [coeff_sub,coeff_reverse,coeff_reverse,natDegree_pow,natDegree_pow,hr,
    revAt_le (by omega),← coeff_sub]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

omit [CharZero K] in
theorem GD.Log.product {f g : Polynomial K} (h : Log q f.reverse A) (k : Log q g.reverse B) :
    Log q (f*g).reverse (A+B) := by rw [reverse_mul_of_domain]; exact h.mul k

omit [CharZero K] in
theorem GD.Log.power (h : Log q f.reverse A) (i : ℕ) : Log q (f^i).reverse (i*A) := by
  rw [reverse_pow]
  exact h.pow _

omit [CharZero K] in
theorem GD.log_X (q : ℕ) : Log q (X : Polynomial K).reverse 0 := by
  rw [reverse,natDegree_X,reflect_one_X]
  exact Log.one

theorem GD.Jet.logs (h : Jet m n q f S) (hf : Log q f A) (hs : Log q S B) (hj : j < q) :
    (m:K)*A.coeff j = (n:K)*B.coeff j := by
  have ht := X_pow_dvd_iff.mp ((hf.theta_iff hs h.base h.value).mp h.theta_eq) j hj
  rwa [coeff_sub,coeff_natCast_mul,coeff_natCast_mul,sub_eq_zero] at ht

theorem Clock.moments [IsAlgClosed K] (h : Clock m n f S c)
    (hf : f.Monic) (hs : S.Monic) (hd : 0 < f.natDegree)
    (hj : 0 < j) (hu : j+1 < S.natDegree) :
    (m:K)*(∑ z ∈ f.roots.toFinset, (f.rootMultiplicity z:K)*z^j) =
      (n:K)*(∑ z ∈ S.roots.toFinset, (S.rootMultiplicity z:K)*z^j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hi : i+1 < S.natDegree-1 := by omega
  have ht := (h.jet hf hs hd (by omega)).logs (log_roots hf _) (log_roots hs _) hi
  simpa only [finsetSum_coeff,coeff_natCast_mul,pole_coeff _ hi] using ht

end J2
