module

public import J2.Path.Apply
public import J2.GD.Positive.Column

/-! # Retaining the column orbits of an intermediate route step -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Sieve Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {L κ : K[X]}
    {r s g M B p q u v len D c : ℕ} {w y : Vertex} {m : List ℕ}

/-- The same representatives describe both projections of a positive side.
The zero order in the second projection is the previous height. -/
theorem PositiveSide.column_positions (s' : PositiveSide P Q H r s g M B p q u v len D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ) :
    Orbits (GD.unitLeading (col H)) L v q := by
  have hh : expand K u (col H) = X^D*expand K v (row H) := by
    rw [expand_eq_comp_X_pow,expand_eq_comp_X_pow,mixed_projections s'.homogeneous]
  have ht := congrArg leadingCoeff hh
  rw [leadingCoeff_expand s'.up',leadingCoeff_mul,(monic_X_pow D).leadingCoeff,one_mul,
    leadingCoeff_expand s'.vp'] at ht
  have he : expand K u (GD.unitLeading (col H)) = X^D*expand K v (GD.unitLeading (row H)) := by
    rw [GD.unitLeading,GD.unitLeading,ht,map_mul,map_mul,expand_C,expand_C,hh,mul_assoc]
  have hd : u*q = D+v*p := by
    have hw := s'.weight
    rw [← Nat.cast_mul,← Nat.cast_mul,s'.width,s'.rise,mul_add,mul_add,
      mul_left_comm v u] at hw
    omega
  refine ⟨s'.vp',ho.orbits.nz,expand_injective s'.up' ?_⟩
  rw [he,ho.orbits.split,map_mul,map_mul,map_pow,map_pow,expand_X,expand_X,← pow_mul,
    ← pow_mul,expand_expand,expand_expand,Nat.mul_comm v u,← mul_assoc,← pow_add,hd]

theorem Transition.orbits (h : Transition P Q r s g w y m) :
    ∃ (H : Plane K) (len : ℕ) (L : K[X]),
      PositiveSide P Q H r s g y.M y.B w.M w.B y.u y.v len (y.u*y.B-y.v*y.M) (y.u-y.v) ∧
      Orbits (GD.unitLeading (col H)) L y.v w.B ∧ masses L = m := by
  cases h with
  | @step _ _ _ _ _ M B u v _ D c _ _ _ side _ _ _ hp =>
    have he : u*B-v*M = D := by
      have := side.weight
      rw [← Nat.cast_mul,← Nat.cast_mul] at this
      omega
    dsimp
    rw [he,← side.source]
    exact ⟨_,_,_,side,side.column_positions hp,rfl⟩

theorem PositiveSide.bound_of_masses [CharZero K] (s : PositiveSide P Q H r s g M B p q u v len D c)
    (ho : Orbits (GD.unitLeading (col H)) L v q) (hm : masses L = m)
    {a : ℕ} (ha : m.all (fun i => decide (i ≤ a)) = true) :
    ∀ x : K, x ≠ 0 → (col H).rootMultiplicity x ≤ a := by
  intro x hx
  rw [← GD.unit_order s.col_ne,ho.order hx]
  by_contra! hn
  have hi := (masses_mem L).mpr ⟨x^v,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  rw [hm] at hi
  exact hn.not_ge (of_decide_eq_true (List.all_eq_true.mp ha _ hi))

end J2
