module

public import J2.FoldPlane.Specialize

/-! # Primitive cancellation for truncated series and their square roots -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

open Good IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {P Q A B T : Plane K} {H : Polynomial K}
    {P' Q' A' B' T' : Plane (ResidueField O)} {H' : Polynomial (ResidueField O)}
    {n i : ℕ}


def Present (O : ValuationSubring K) (H : Polynomial K) : Prop :=
  ∃ H', RedPoly O H H'

theorem Present.mul {L : Polynomial K} (h : Present O H) (g : Present O L) : Present O (H*L) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.mul b⟩

theorem Present.sum {f : ℕ → Polynomial K} {s : Finset ℕ} (h : ∀ i ∈ s, Present O (f i)) :
    Present O (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by rw [Finset.sum_empty]; exact red_poly_zero O⟩
  | @insert i s hi ih =>
    obtain ⟨_,a⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨_,b⟩ := ih fun k hk => h _ (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi]
    exact ⟨_,a.add b⟩

variable [IsAlgClosed K]

theorem red_quotient (ha : RedPlane O A A') (hn : border A' ≠ 0)
    (h : Agree n P (A*B)) (hp : ∀ i, i < n → Present O (coeffX P i)) :
    ∀ i, i < n → Present O (coeffX B i) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := coeffX_eq h hi
    rw [coeffX_mul,Finset.sum_range_succ',coeffX_zero,Nat.sub_zero] at he
    have hv : Present O (∑ j ∈ Finset.range i, coeffX A (j+1) * coeffX B (i-(j+1))) := by
      apply Present.sum
      intro j hj
      rw [Finset.mem_range] at hj
      exact Present.mul ⟨_,red_x ha _⟩ (ih _ (by omega) (by omega))
    obtain ⟨_,hs⟩ := hv
    obtain ⟨_,hr⟩ := hp _ hi
    obtain ⟨g,hg,_⟩ := (red_head ha).cancel hn (hr.sub hs)
      (eq_sub_iff_add_eq'.mpr he.symm).symm
    exact ⟨g,hg⟩

theorem red_factor_zero {L N : Polynomial K} (hr : RedPoly O H H') (hn : H' ≠ 0)
    (h : RedPoly O L 0) (he : L = H*N) : RedPoly O N 0 := by
  obtain ⟨u,g,hu⟩ := hr.cancel hn h he
  rwa [(mul_eq_zero.mp hu.symm).resolve_left hn] at g

theorem red_root (h : Agree 3 P (A^2)) (ha : Bound (axis 0) A 2)
    (h₂ : (2:Polynomial (ResidueField O)) ≠ 0)
    (hr : RedPoly O (border A) H') (hn : H' ≠ 0)
    (hp : ∀ i, 0 < i → i < 3 → RedPoly O (coeffX P i) 0) :
    ∃ A', RedPlane O A A' ∧ border A' = H' ∧ ∀ i, 0 < i → coeffX A' i = 0 := by
  have ht := (RedPoly.ofNat O 2).mul hr
  have hu := mul_ne_zero h₂ hn
  have h₁ : RedPoly O (coeffX A 1) 0 := by
    apply red_factor_zero ht hu (hp 1 (by decide) (by decide))
    have he := coeffX_eq h (by decide : 1 < 3)
    norm_num [sq,coeffX_mul,Finset.sum_range_succ] at he
    linear_combination he
  have h₃ : RedPoly O (coeffX A 2) 0 := by
    have hg := (hp 2 (by decide) (by decide)).sub (h₁.pow 2)
    rw [zero_pow (by decide),sub_zero] at hg
    apply red_factor_zero ht hu hg
    have he := coeffX_eq h (by decide : 2 < 3)
    norm_num [sq,coeffX_mul,Finset.sum_range_succ] at he
    linear_combination he
  have hz : ∀ i, 0 < i → RedPoly O (coeffX A i) 0 := by
    intro i hi
    by_cases hj : i ≤ 2
    · interval_cases i
      · exact h₁
      · exact h₃
    rw [ha.coeffX_zero (by omega)]
    exact red_poly_zero O
  obtain ⟨A',hh⟩ := red_low O ha (fun i _ => by
    cases i with
    | zero => exact ⟨_,by rw [coeffX_zero]; exact hr⟩
    | succ i => exact ⟨_,hz _ (Nat.succ_pos _)⟩)
  exact ⟨_,hh,(red_head hh).eq hr rfl,fun i hi => red_zero hh i (hz i hi)⟩

end J2.FoldPlane
