module

public import J2.Good.Primitive

/-! # A common denominator for a sequence over a Noetherian subring -/

@[expose] public section
noncomputable section
namespace J2.Critical
open Polynomial IsLocalRing Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {R : Subalgebra ℤ K} {c a b d t : K} {i j k n m : ℕ}
    {f g h : K[X]} {F G H : (ResidueField O)[X]}

/-- A sequence in a finitely generated subring admits a common scalar
    making all terms integral and one of them a unit. -/
theorem minimum [IsAlgClosed K] (hR : R.FG) (ho : ∀ x ∈ R, x ∈ O)
    (p : ℕ → K) (hp : ∀ i, p i ∈ R) (hn : ∃ i, p i ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ (∀ i, p i*d ∈ O) ∧ ∃ i, p i*d = 1 := by
  classical
  let := isNoetherianRing_of_fg hR
  let q : ℕ → R := fun i => ⟨p i,hp i⟩
  obtain ⟨j,hj⟩ := hn
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R)
    (Set.range q)).mp (IsNoetherian.noetherian _)
  let T := insert (q j) s
  obtain ⟨d,hd,hm,i,hi⟩ := weighted O (fun x : T => (x.val : K)) (fun _ => 1)
    (fun _ => Nat.one_pos) ⟨⟨q j,Finset.mem_insert_self ..⟩,hj⟩
  simp only [pow_one] at hm hi
  refine ⟨d,hd,?_,?_⟩
  · let M : Submodule R R :=
      { carrier := {x | (x : K)*d ∈ O}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          change ((x+y : R) : K)*d ∈ O
          rw [Subalgebra.coe_add,add_mul]
          exact add_mem hx hy
        smul_mem' := by
          intro x y hy
          change ((x*y : R) : K)*d ∈ O
          rw [Subalgebra.coe_mul,mul_assoc]
          exact mul_mem (ho _ x.property) hy }
    have ht : Submodule.span R (Set.range q) ≤ M := by
      rw [he,Submodule.span_le]
      exact fun x hx => hm ⟨x,Finset.mem_insert_of_mem hx⟩
    exact fun k => ht (Submodule.subset_span (Set.mem_range_self k))
  have ht : (↑T : Set R) ⊆ Set.range q := by
    rw [show T = insert (q j) s from rfl,Finset.coe_insert]
    exact Set.insert_subset (Set.mem_range_self j) hs
  obtain ⟨k,hk⟩ := ht i.property
  rw [← hk] at hi
  exact ⟨k,hi⟩

end J2.Critical
