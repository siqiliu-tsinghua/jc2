module

public import J2.QuarticSeven.Input
public import J2.TripleSpectrum.Data
public import J2.Cover.Recover

/-! # The common cubic on the adjacent edge of slope one half -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial Residue Poles Cluster

open TripleSpectrum Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W G H : Plane K} {z w v J : K} {i j p q : ℕ}
    {a b d : K} {m : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem overlap (h : Bound (mixed 7 1) P (m*20:ℤ))
    (g : Bound (mixed 1 2) P m) (a : K) :
    let U := MvPolynomial.C a*reindex (mixed 7 1) (m*20:ℤ) 1 P
    Bound (inward 13 2) U (-(13*↑(m*3:ℕ))) ∧
    focus 13 2 (m*3) U = MvPolynomial.C a*reindex (mixed 1 2) m 1 P := by
  constructor
  · apply Bound.C_mul
    intro t ht
    obtain ⟨u,hu,rfl⟩ := reindex_hit ht
    have he := g _ hu
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hu)),
      wt_mixed,Nat.cast_mul]
    rw [wt_mixed] at he
    norm_num at he ⊢
    omega
  dsimp only [focus]
  rw [reindex_C_mul,P.as_sum,map_sum,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_inward,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr (h _ ht)),wt_mixed,wt_mixed]
  push_cast
  congr 3
  ring_nf

theorem mother (h : Branch P Q H z 60 3 5 50 10 7 1 20 6 7) (t : Rising P 3 1 3 1 2) :
    ∃ w a b : K, w ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      Bound (mixed 1 2) P 3 ∧ Bound (mixed 1 2) Q 5 ∧
      border (reindex (mixed 1 2) 3 1 P) = C a*cubic w^3 ∧
      border (reindex (mixed 1 2) 5 1 Q) = C b*cubic w^5 := by
  obtain ⟨T,c,d,hn,hh,ht,hx,hc,hd,he,hq,hf⟩ := t.mother h.minimal h.degrees
  have hv := base_gap t hh ht hx hc he
  have hg := row_degree hh hx (by decide)
  have hr : row T ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hg; contradiction
  have hs : (row T).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
  have hv' : (row T).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact fun he => hv.not_ge ((rootMultiplicity_pos hr).mpr he)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(row T).coeff 0/(row T).leadingCoeff)
    (by decide : 0 < 2)
  have hw' : w ≠ 0 := by
    intro hz
    apply div_ne_zero (neg_ne_zero.mpr hv') hs
    rw [← hw,hz]; simp
  have ht' : col T = C (row T).leadingCoeff*cubic w := by
    have hp := mixed_projections (u := 1) (v := 2) (D := 1) (H := T) (by exact hh)
    rw [pow_one,comp_X] at hp
    have hg' := eq_X_add_C_of_natDegree_le_one hg.le
    conv_lhs => rw [hp,hg',add_comp,mul_comp,C_comp,X_comp,C_comp]
    have hr' : C (row T).leadingCoeff*C (w^2) = -C ((row T).coeff 0) := by
      rw [← map_mul,hw,mul_div_cancel₀ _ hs,map_neg]
    rw [cubic,show (row T).coeff 1 = (row T).leadingCoeff by rw [← hg,coeff_natDegree]]
    linear_combination X*hr'
  have hp : Bound (mixed 1 2) P 3 := t.top.bound
  have hq' : Bound (mixed 1 2) Q 5 := hq.bound
  refine ⟨w,c*(row T).leadingCoeff^3,d*(row T).leadingCoeff^5,hw',mul_ne_zero hc
    (pow_ne_zero _ hs),mul_ne_zero hd (pow_ne_zero _ hs),hp,hq',?_,?_⟩
  · rw [hp.border_reindex]
    change col (face _ _ P) = _
    norm_num at he
    rw [he,map_mul,map_pow,col_C,ht',mul_pow,map_mul,map_pow,mul_assoc]
  rw [hq'.border_reindex]
  change col (face _ _ Q) = _
  norm_num at hf
  rw [hf,map_mul,map_pow,col_C,ht',mul_pow,map_mul,map_pow,mul_assoc]

end J2.QuarticSeven
