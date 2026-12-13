module

public import J2.Approx.Lift
public import J2.Univariate.Valuation

/-! # Finite lifting in the reverse direction

No bound on total degree is needed here. A weighted lower bound inside a
single branch supplies all divisibilities. A low remainder can then be
discarded when comparing the lifted root with a candidate of larger height.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Approx
open Residue

variable {K : Type*} [Field K] [CharZero K] {P S T R : Plane K} {f : Polynomial K}
  {m n q l a b : ℕ}

theorem lift_free (hn : 1 < n) (hp : border P = f^n)
    (test : ∀ {q : ℕ} {g : Polynomial K}, q < l → PowerRow n P q g → f^(n-1) ∣ g) :
    ∃ S, border S = f ∧ x K^l ∣ P-S^n := by
  induction l with
  | zero => exact ⟨vertical f,border_vertical _,by simp⟩
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      refine ⟨vertical f,border_vertical _,?_⟩
      rw [pow_one]
      exact x_dvd (by rw [map_sub,hp,map_pow,border_vertical,sub_self])
    obtain ⟨S,hs,T,he⟩ := ih fun ht => test (by omega : _ < j+1)
    by_cases ht : border T = 0
    · exact ⟨S,hs,by rw [he,pow_succ]; exact mul_dvd_mul_left _ (x_dvd ht)⟩
    obtain ⟨g,hg⟩ := test (Nat.lt_succ_self j) ⟨by omega,ht,S,T,he,rfl⟩
    let W := C (n:K)⁻¹*vertical g
    obtain ⟨Z,hZ,hz⟩ := correction S W (by omega : 0 < j) n
    have hn' : (n:Polynomial K)*Polynomial.C (n:K)⁻¹ = 1 := by
      rw [← Polynomial.C_eq_natCast,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),map_one]
    have hh : border (T-Z) = 0 := by
      rw [map_sub,hz,hs,hg,show W = C (n:K)⁻¹*vertical g from rfl,
        map_mul,border_C,border_vertical]
      linear_combination -f^(n-1)*g*hn'
    refine ⟨S+x K^j*W,?_,?_⟩
    · rw [map_add,map_mul,map_pow,border_x,zero_pow hj,zero_mul,add_zero,hs]
    rw [hZ,← sub_sub,he,← mul_sub,pow_succ]
    exact mul_dvd_mul_left _ (x_dvd hh)

theorem lift_weighted [IsAlgClosed K] (hn : 1 < n) (hm : 0 < m) (hb : 0 < b)
    (hp : border P = Polynomial.X^(n*m))
    (hw : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hl : b*(l-1) < a*(m+1)) :
    ∃ S, border S = Polynomial.X^m ∧ x K^l ∣ P-S^n := by
  have hs : Starts P (n*m) :=
    ⟨by rw [hp]; simp,by rw [hp,Polynomial.natTrailingDegree_X_pow]⟩
  refine lift_free hn (by rw [hp,mul_comm,pow_mul]) ?_
  intro q g hq h
  rw [← pow_mul,mul_comm]
  apply dvd_of_xt
  by_contra! he
  rcases le_total (a*m) (b*q) with hv|hv
  · have ht := h.weight hn hm hs hw hv
    have hu := Nat.mul_le_mul_left a (show m+(g.natTrailingDegree+1) ≤ n*m by
      rw [show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega]]; omega)
    have hv' := Nat.mul_le_mul_left b (show q ≤ l-1 by omega)
    simp only [mul_add,mul_one] at hu hl
    omega
  have ht := h.weight hn hm hs (weaken (u := q) (v := m) hw hb (by
    rw [mul_comm q,mul_comm m]; exact hv)) (mul_comm _ _).le
  rw [show n*m = (n-1)*m+m by rw [← Nat.succ_mul,show (n-1).succ = n by omega],
    mul_add,mul_comm m q] at ht
  exact (Nat.not_le.mpr he) (Nat.le_of_mul_le_mul_left (by omega) h.pos)

theorem compare_low (hn : 1 < n) (hs : border S = Polynomial.X^m)
    (ht : border T = Polynomial.X^m) (hr : Low R ((n-1)*m))
    (he : x K^l ∣ S^n-T^n-R) : x K^l ∣ S-T := by
  by_contra hd
  obtain ⟨q,W,hw,hW⟩ := first_nonzero_row (show S-T ≠ 0 by
    intro h; exact hd (by rw [h]; exact dvd_zero _))
  have hq : 0 < q := by
    by_contra! hu
    have hi := congrArg border hw
    rw [show q = 0 by omega,pow_zero,one_mul,map_sub,hs,ht,sub_self] at hi
    exact hW hi.symm
  have hl : q < l := by
    by_contra! hu
    exact hd (by rw [hw]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hu) _)
  obtain ⟨Z,hZ,hz⟩ := correction T W hq n
  rw [show S = T+x K^q*W by rw [← hw]; ring,hZ,add_sub_cancel_left] at he
  rw [ht,← pow_mul,mul_comm m,← Polynomial.C_eq_natCast,mul_assoc] at hz
  have hn' : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv := x_dvd_entry he hl ((border W).natDegree+(n-1)*m)
  rw [entry_sub,entry_row,hz,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul,sub_eq_zero] at hv
  have hh := hr _ (mem_support_iff.mpr (show entry R q _ ≠ 0 by
    rw [← hv]; exact mul_ne_zero hn' (Polynomial.leadingCoeff_ne_zero.mpr hW)))
  rw [wt_axis,idx_right] at hh
  omega

end J2.Approx
