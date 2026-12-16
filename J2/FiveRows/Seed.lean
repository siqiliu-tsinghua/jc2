module

public import J2.FoldPlane.Moment
public import J2.Univariate.Reverse

/-! # Reading the normalized split as a reversed cubic on the first folded row -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

variable {K : Type*} [Field K]
    {P Q H U V G W R T E : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

def seed (b : K) (L : K[X]) := C (b^4)*L.reverse

theorem seed_base (h : L.Monic) (b : K) : (seed b L).coeff 0 = b^4 := by
  rw [seed,coeff_C_mul,coeff_zero_reverse,h.leadingCoeff,mul_one]

theorem seed_degree (hb : b ≠ 0) (hn : L.eval 0 ≠ 0) (hd : L.natDegree = 3) :
    (seed b L).natDegree = 3 := by
  rw [seed,natDegree_C_mul (pow_ne_zero 4 hb)]
  refine le_antisymm ((reverse_natDegree_le _).trans_eq hd) (le_natDegree_of_ne_zero ?_)
  rwa [coeff_reverse,hd,revAt_le (by decide),Nat.sub_self,coeff_zero_eq_eval_zero]

theorem seed_coeff (h : Lower 32 P) (ho : Orbits f L 5 1)
    (hd : L.natDegree = 3)
    (hf : border (MvPolynomial.C z*focus 6 5 32 P) = f^2) (k : ℕ) :
    z*read 32 P k 0 = (L.reverse^2).coeff k := by
  rw [← reverse_pow]
  by_cases hk : k ≤ 6
  · have hc := congrArg (fun r : K[X] => r.coeff (5*(6-k)+2)) hf
    rw [border_coeff,ho.split,mul_pow,← map_pow,pow_one,coeff_X_pow_mul,
      coeff_expand_mul' (by decide)] at hc
    change z*read 32 P k 0 = _
    rw [coeff_reverse,natDegree_pow,hd,revAt_le (by omega),
      (show At 32 k 0 (6*k) (5*(6-k)+2) by unfold At; omega).read_eq]
    change entry (MvPolynomial.C z*focus 6 5 32 P) 0 (5*(6-k)+2) = _ at hc
    rw [entry_scale,
      h.focus_read (a := 6) (b := 5) (m := 32) (by decide) (q := 6*k) (by norm_num; omega)] at hc
    exact hc
  rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
    (by rw [natDegree_pow,hd]; omega)),Fold.read,ite_eq_right (by omega),mul_zero]

theorem seed_row [CharZero K] (h : Fifth P Q R H f L J b) :
    L.Monic ∧ L.natDegree = 3 ∧
    ∀ k, read 32 P k 0 = (seed (-b) L^2).coeff k := by
  obtain ⟨α,β,J',ha,_,s⟩ := h.toColumn.child h.toOnSlope
  have hm : L.Monic := by
    have ht := s.monic
    rw [Monic,h.orbits.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand h.orbits.pp] at ht
    exact ht
  have hd : L.natDegree = 3 := by
    have ht := s.degree
    rw [h.orbits.total] at ht
    omega
  have hv := seed_coeff h.tie.first h.orbits hd s.first
  have h₀ := hv 0
  rw [(show At 32 0 0 0 32 by constructor <;> decide).read_eq,TwoTwentyFive.Full.base h.shapeP,
    ← reverse_pow,coeff_zero_reverse,(hm.pow _).leadingCoeff] at h₀
  refine ⟨hm,hd,fun k => mul_left_cancel₀ ha ?_⟩
  rw [hv,seed,mul_pow,← map_pow,← pow_mul,coeff_C_mul,← mul_assoc,h₀,one_mul]

end J2.FiveRows
