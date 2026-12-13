module

public import J2.Residue.Compare
public import J2.Univariate.Valuation

/-! # From local expansions to bounds on a rational denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {r d W H : Polynomial K} {e N j : ℕ} {k : K}

theorem Expansion.order (h : Expansion r d W e N) (hd : d ≠ 0) (hj : j < N)
    (hw : X^j ∣ W) (hn : W.coeff j ≠ 0) :
    r ≠ 0 ∧ d.rootMultiplicity 0+j ≤ r.rootMultiplicity 0+e := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have hs : S ≠ 0 := by
    intro hh
    rw [hh,zero_sub,dvd_neg,← mul_assoc] at ht
    have ha := coprime_linear (show (U*C c).eval 0 ≠ 0 by
      rw [eval_mul,eval_C]; exact mul_ne_zero hu hc)
    rw [map_zero,sub_zero] at ha
    exact hn (X_pow_dvd_iff.mp (ha.pow_left.dvd_of_dvd_mul_left ht) _ hj)
  have hr : r ≠ 0 := by
    intro hh
    rw [hh,mul_zero,zero_mul] at he
    exact mul_ne_zero hd hs he.symm
  have hj' := xt_of_dvd hs ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw (C c)) U)).mp
    ((pow_dvd_pow X hj.le).trans ht))
  have he' := congrArg natTrailingDegree he
  have hx := pow_ne_zero e (X_ne_zero (R := K))
  rw [natTrailingDegree_mul (mul_ne_zero hx hr) hU,natTrailingDegree_mul hx hr,
    natTrailingDegree_X_pow,xt_zero hu,natTrailingDegree_mul hd hs] at he'
  rw [row_order_zero,row_order_zero]
  exact ⟨hr,by omega⟩

theorem Expansion.clear (h : Expansion r d W e N) (hd : d ≠ 0) (hh : r*H = C k*d) :
    ∃ c : K, c ≠ 0 ∧ X^N ∣ C k*X^e-H*(C c*W) := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  have hb : U*(C k*X^e-H*(C c*W)) = H*(S-U*(C c*W)) := by
    apply mul_left_cancel₀ hd
    linear_combination H*he - X^e*U*hh
  have ha := coprime_linear hu
  rw [map_zero,sub_zero] at ha
  exact ⟨c,hc,ha.pow_left.dvd_of_dvd_mul_left (hb.symm ▸ dvd_mul_of_dvd_right ht H)⟩

/-- The degree budget is exhausted by the allowed finite poles. -/
theorem denominator [IsAlgClosed K] (hd : d ≠ 0) (hr : r ≠ 0) (hh : H ≠ 0)
    (hdeg : r.natDegree + H.natDegree ≤ d.natDegree)
    (ho : ∀ t : K, d.rootMultiplicity t ≤ r.rootMultiplicity t + H.rootMultiplicity t) :
    ∃ k : K, r*H = C k*d := by
  classical
  have hp := mul_ne_zero hr hh
  have ht : d ∣ r*H := by
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hd
    apply Multiset.le_iff_count.mpr
    intro t
    rw [count_roots,count_roots,rootMultiplicity_mul hp]
    exact ho t
  obtain ⟨g,hg⟩ := ht
  have hn : g ≠ 0 := fun he => hp (by rw [hg,he,mul_zero])
  have h := congrArg natDegree hg
  rw [natDegree_mul hr hh,natDegree_mul hd hn] at h
  exact ⟨g.coeff 0,by rw [hg,mul_comm,← eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)]⟩

end J2.Residue
