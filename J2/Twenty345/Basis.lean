module

public import J2.Twenty345.Rows

/-! # Five interpolation polynomials and successive multiples of their node polynomial -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue Hankel
variable {K : Type*} [Field K] {s : Finset K} {n i : ℕ} {A : K[X]}

abbrev Index (s : Finset K) (n : ℕ) := ↥s ⊕ Fin n

def basis (s : Finset K) (n : ℕ) (α : K → K) : Index s n → Plane K :=
  Sum.elim (fun r => lines α (s.erase r.val)) (fun r => lines α s*y K^r.val)

theorem basis_free (s : Finset K) (n : ℕ) (α : K → K) : FreeBorder (basis s n α) := by
  intro v hv
  let a (i : ↥s) := v (.inl i)
  let b (i : Fin n) := v (.inr i)
  have he : (∑ i : ↥s, C (a i)*nodes (s.erase i.val)) +
      nodes s*(∑ i : Fin n, C (b i)*X^i.val) = 0 := by
    rw [Fintype.sum_sum_type] at hv
    simp only [basis,Sum.elim_inl,Sum.elim_inr,map_mul,lines_border,map_pow,border_y] at hv
    rw [Finset.mul_sum]
    simpa only [a,b,mul_left_comm (nodes s) (C _)] using hv
  have ha (i : ↥s) : a i = 0 := by
    have hx := congrArg (eval i.val) he
    have hz : (nodes s).eval i.val = 0 := by rw [nodes_split i.property]; simp
    rw [eval_add,sum_values,eval_mul,hz,zero_mul,add_zero,eval_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right (nodes_eval (by simp))
  simp only [ha,map_zero,zero_mul,Finset.sum_const_zero,zero_add] at he
  have h₁ := (mul_eq_zero.mp he).resolve_left (nodes_monic s).ne_zero
  rintro (i|i)
  · exact ha i
  have hx := congrArg (fun D : K[X] => D.coeff i.val) h₁
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    coeff_C_mul_X_pow,ite_eq_left rfl,coeff_zero] at hx
  · exact hx
  intro j _ h
  rw [coeff_C_mul_X_pow,ite_eq_right (fun e => h (Fin.ext e.symm))]

theorem basis_low (α : K → K) (r : Index s n) : Low (basis s n α r) (s.card+n) := by
  cases r with
  | inl r =>
    apply (lines_bound α (s.erase r.val)).mono
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨_,r.property⟩)
    rw [Finset.card_erase_of_mem r.property]
    omega
  | inr r =>
    have hy : Bound (axis 1) (y K^r.val) r.val := ((bound_y _ _).pow _).mono (by simp)
    apply ((lines_bound α s).mul hy).mono
    omega

theorem at_coeff (h : ∀ k, k < i → A.coeff k = 0) : At i A (A.coeff i) := by
  obtain ⟨p,he⟩ := X_pow_dvd_iff.mpr h
  exact ⟨p,he,by rw [he,← coeff_zero_eq_eval_zero]; simpa using (coeff_X_pow_mul p i 0).symm⟩

def top (s : Finset K) (w : K → K) (r : ↥s) :=
  (nodes (s.erase r.val)).eval r.val^2*w r.val

theorem top_sum (w : K → K) (r t : ↥s) :
    ∑ z ∈ s, ((nodes (s.erase r.val)*nodes (s.erase t.val)).eval z*w z) =
      Matrix.diagonal (top s w) r t := by
  rw [Finset.sum_eq_single_of_mem _ r.property,eval_mul]
  · by_cases he : r = t
    · subst t
      rw [Matrix.diagonal_apply_eq,top,pow_two]
    rw [Matrix.diagonal_apply_ne _ he,nodes_split (Finset.mem_erase.mpr
      ⟨show r.val ≠ t.val from fun e => he (Subtype.ext e),r.property⟩)]
    simp
  intro z hz hn
  rw [eval_mul,nodes_split (Finset.mem_erase.mpr ⟨hn,hz⟩)]
  simp

end J2.Twenty345
