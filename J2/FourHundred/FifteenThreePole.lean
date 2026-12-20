module

public import J2.TwoRoots.Eval
public import J2.Residue.Zoom

/-! # Reading the (5,4) bound from a parametrized arc -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open TwoRoots

private def cost (d : Exponent) : ℕ := 5*d 0+4*d 1

private def clearTerm (P U V : Plane K) (n : ℕ) (d : Exponent) :=
  x K^(n-cost d)*(MvPolynomial.C (P.coeff d)*(U^d 0*V^d 1))

private theorem clear_eval (P U V : Plane K) {d : Exponent} (hd : cost d ≤ n) :
    embed K (clearTerm P U V n d) = embed K (x K)^n*
      atPair (base K) (embed K U/embed K (x K)^5) (embed K V/embed K (x K)^4)
        (MvPolynomial.monomial d (P.coeff d)) := by
  rw [clearTerm,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,monomial_pair,
    map_mul,map_mul,map_pow,map_pow,at_x,at_y,at_C,div_pow,div_pow,← pow_mul,← pow_mul]
  have ht : embed K (x K)^n = embed K (x K)^(n-cost d) *
      (embed K (x K)^(5*d 0)*embed K (x K)^(4*d 1)) := by
    rw [← pow_add,← pow_add,show n-cost d+(5*d 0+4*d 1) = n from Nat.sub_add_cancel hd]
  rw [ht]
  change _ * (base K _ * _) = _
  have := sx_ne K
  field_simp

private theorem clear_high (hu : border U = C a) (hv : border V = C b*X)
    (ha : a ≠ 0) (hb : b ≠ 0) (P : Plane K) {d : Exponent} (hd : d ∈ P.support)
    (hh : ∀ s ∈ P.support, cost s ≤ cost d) :
    border (∑ s ∈ P.support, clearTerm P U V (cost d) s) ≠ 0 := by
  intro he
  have ht := congrArg (fun p => Polynomial.coeff p (d 1)) he
  simp only [map_sum,finsetSum_coeff,coeff_zero] at ht
  rw [Finset.sum_eq_single_of_mem d hd] at ht
  · rw [clearTerm,tsub_self,pow_zero,one_mul,map_mul,border_C,map_mul,map_pow,map_pow,
      hu,hv,mul_pow,← map_pow,← map_pow,← mul_assoc,← mul_assoc,← map_mul,← map_mul,
      coeff_C_mul_X_pow] at ht
    simp [ha,hb,MvPolynomial.mem_support_iff.mp hd] at ht
  intro s hs hn
  rcases (hh s hs).eq_or_lt with e|e
  · have hy : s 1 ≠ d 1 := by
      intro hy
      apply hn
      unfold cost at e
      exact exp_ext (by omega) hy
    rw [clearTerm,e,tsub_self,pow_zero,one_mul,map_mul,border_C,map_mul,map_pow,map_pow,
      hu,hv,mul_pow,← map_pow,← map_pow,← mul_assoc,← mul_assoc,← map_mul,← map_mul,
      coeff_C_mul_X_pow]
    simp [Ne.symm hy]
  · simp [clearTerm,zero_pow (Nat.sub_pos_of_lt e).ne']

/-- A nonzero constant and a nonzero multiple of the free variable distinguish
the terms on the leading line of weight (5,4). -/
theorem arc_bound (hu : border U = C a) (hv : border V = C b*X)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (he : embed K (x K)^n *
      atPair (base K) (embed K U/embed K (x K)^5) (embed K V/embed K (x K)^4) P =
        embed K H) :
    Bound (dir 5 4) P ↑n := by
  intro t ht
  obtain ⟨d,hd,hh⟩ := P.support.exists_max_image cost ⟨t,ht⟩
  have hh' := hh t ht
  rw [wt_dir]
  suffices cost d ≤ n by unfold cost at hh' this; omega
  by_contra! h
  apply clear_high hu hv ha hb P hd hh
  have heq : ∑ s ∈ P.support, clearTerm P U V (cost d) s = x K^(cost d-n)*H := by
    apply inj K
    rw [map_sum,map_mul,map_pow,← he,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
    conv_rhs => rw [P.as_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => clear_eval _ _ _ (hh s hs)
  rw [heq,map_mul,map_pow,border_x,zero_pow (Nat.sub_pos_of_lt h).ne',zero_mul]

end J2.FourHundred.FifteenThree
