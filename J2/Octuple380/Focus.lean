module

public import J2.Octuple380.Central

/-! # Preserving the central coefficients while descending the upper edges -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J : K} {i j m n k e l : ℕ}

def Focus (P : Plane K) (f : Polynomial K) : Prop :=
  ∃ (a b : K) (W : Plane K), border W = f ∧
    subst (x K) (C a*x K^3+C b*x K^5+x K^6*y K) P = x K^54*W

theorem focus (h : Bound (mixed 7 2) P 57) (h' : Bound (mixed 1 2) P 3) (a : K) :
    Focus (C a*reindex (mixed 7 2) 57 1 P) (Polynomial.C a*col (face (mixed 1 2) 3 P)) := by
  refine ⟨0,0,C a*reindex (mixed 1 2) 3 1 P,by rw [map_mul,border_C,h'.border_reindex],?_⟩
  simp only [map_zero,zero_mul,zero_add,map_mul,subst_C]
  rw [mul_left_comm _ (C a)]
  congr 1
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := h _ hm
  have ht := h' _ hm
  rw [reindex_monomial,reindex_monomial,monomial_pair,monomial_pair,
    idx_left,idx_left,idx_right,idx_right,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,← pow_mul,← mul_assoc (x K^_),← pow_add,mul_left_comm (x K^54),
    ← mul_assoc (x K^54),← pow_add]
  rw [wt_mixed,wt_mixed]
  rw [wt_mixed] at hh ht
  congr 3
  omega

theorem Focus.shift (h : Focus P f) (hl : 1 < l) (hz : z ≠ 0 → 2 ∣ l+1) :
    Focus (subst (x K) (shiftY l z) P) f := by
  by_cases h₀ : z = 0
  · simpa [shiftY,h₀] using h
  obtain ⟨a,b,W,hb,he⟩ := h
  have hd := hz h₀
  by_cases h₃ : l = 3
  · refine ⟨a-z,b,W,hb,?_⟩
    rw [← he,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,h₃,map_sub]
    congr 2
    ring
  by_cases h₅ : l = 5
  · refine ⟨a,b-z,W,hb,?_⟩
    rw [← he,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,h₅,map_sub]
    congr 2
    ring
  have hh : 0 < l-6 := by omega
  refine ⟨a,b,subst (x K) (shiftY (l-6) z) W,?_,?_⟩
  · rw [border_subst,hb]
    simp [shiftY,hh.ne']
  have hv := congrArg (subst (x K) (shiftY (l-6) z)) he
  rw [subst_subst,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,subst_x,
    subst_C,subst_C,subst_y,map_mul,map_pow,subst_x] at hv
  rw [← hv,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,subst_C,subst_x,
    shiftY]
  have hx : x K^6*x K^(l-6) = x K^l := by rw [← pow_add,show 6+(l-6)=l by omega]
  congr 2
  linear_combination -C z*hx

end J2.Octuple380
