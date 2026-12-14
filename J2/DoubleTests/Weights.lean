module

public import J2.DoubleTests.Probe

/-! # Building weights with prescribed vanishing orders at the reverse roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R G : Plane K} {f : Polynomial K} {z : K}
    {m n i j k d a b t γ E L : ℕ}

def Realized (γ j : ℕ) (P : Plane K) : Prop :=
  ∃ G : Plane K, Level (dir 1 γ) G j ∧ border G = X^j ∧ invert γ j G = P

theorem Realized.mul (h : Realized γ i P) (g : Realized γ j Q) :
    Realized γ (i+j) (P*Q) := by
  obtain ⟨U,hU,h₁,rfl⟩ := h
  obtain ⟨V,hV,h₂,rfl⟩ := g
  refine ⟨U*V,?_,by rw [map_mul,h₁,h₂,pow_add],?_⟩
  · unfold Level
    rw [Nat.cast_add,add_mul]
    exact hU.mul hV
  unfold invert
  rw [Nat.cast_add,add_mul]
  exact hU.reindex_mul hV 1

theorem Realized.one (γ : ℕ) : Realized γ 0 (1:Plane K) := by
  refine ⟨1,?_,by simp,?_⟩
  · simpa [Level] using (bound_C (dir 1 γ) (1:K))
  unfold invert
  simp only [Nat.cast_zero,zero_mul]
  rw [show (1:Plane K) = MvPolynomial.monomial (idx 0 0) 1 by simp [monomial_pair],
    reindex_term]
  simp [wt_idx,monomial_pair]

theorem Realized.pow (h : Realized γ i P) (k : ℕ) : Realized γ (i*k) (P^k) := by
  induction k with
  | zero => rw [mul_zero,pow_zero]; exact .one _
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul h

theorem linear (hg : 0 < γ) (z : K) :
    Realized γ 1 (y K - MvPolynomial.C z) := by
  have hv : Bound (dir 1 γ) (y K) γ := bound_y K _
  have hw : Bound (dir 1 γ) (x K^γ) γ := by simpa using (bound_x K (dir 1 γ)).pow γ
  refine ⟨y K-MvPolynomial.C z*x K^γ,?_,by simp [hg.ne'],?_⟩
  · simpa [Level] using (hv.sub (hw.C_mul z))
  have hy : reindex (dir 1 γ) γ 1 (y K) = y K := by
    rw [show y K = MvPolynomial.monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair,monomial_pair]
  have hx : reindex (dir 1 γ) γ 1 (x K^γ) = 1 := by
    rw [show x K^γ = MvPolynomial.monomial (idx γ 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_pair]
  simp [invert,reindex_C_mul,hy,hx]

open scoped Classical in
theorem weights (hg : 0 < γ) (S : Finset K) (e : K → ℕ) (hs : ∑ z ∈ S, e z ≤ j) :
    ∃ G : Plane K, Level (dir 1 γ) G j ∧ border G = X^j ∧
      ∀ z ∈ S, (y K - MvPolynomial.C z)^e z ∣ invert γ j G := by
  let l := j-∑ z ∈ S, e z
  have hp : Realized γ (∑ z ∈ S, e z) (∏ z ∈ S, (y K-MvPolynomial.C z)^e z) := by
    clear hs l
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact .one _
    | @insert z s hz ih =>
      rw [Finset.sum_insert hz,Finset.prod_insert hz]
      exact (by simpa using (linear hg z).pow (e z) :
        Realized γ (e z) _).mul ih
  have hl : ∑ z ∈ S, e z + 1*l = j := by unfold l; omega
  have h := hp.mul ((linear hg (0:K)).pow l)
  rw [hl] at h
  obtain ⟨G,hG,h₀,hh⟩ := h
  exact ⟨G,hG,h₀,fun z hz => hh.symm ▸ dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem _ hz) _⟩

end J2.DoubleTests
