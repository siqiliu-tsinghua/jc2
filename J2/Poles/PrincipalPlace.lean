module

public import J2.Poles.PrincipalBound
public import J2.Path.Horizontal
public import J2.Transfer.Branch
public import J2.Poles.Face

/-! # The unique exterior place of a principal crossing -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H U : Plane K} {z : K} {f W : Polynomial K}
  {r s g A M B u D c k n : ℕ} {J : K}

theorem Principal.face (h : Principal r s D c B k n P Q f W J)
    (hr : 1 < r) (hs : r < s) (hc : Nat.Coprime r s) (hd : 0 < D) :
    Face r s D c B P Q f J :=
  ⟨hr,hs,hc,hd,h.bound,h.monic,h.deg,h.clock,h.first,h.second,h.jn,h.equation⟩

/-- A horizontal excess of one step gives a single nonzero place, of full
multiplicity, on the highest row. This place survives polynomial shears. -/
theorem principal_place [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z g r s M B u 1 D c k) (w : Normal P Q r s A B)
    (hco : Nat.Coprime D c) (hd : (slice U (r*B)).natDegree = r*D)
    (h₀ : (slice U (r*B)).eval 0 = 1)
    (ho : ∀ t : K, t ≠ 0 → (slice U (r*B)).rootMultiplicity t =
      (slice P (r*B)).rootMultiplicity t) :
    ∃ t : K, t ≠ 0 ∧ (slice U (r*B)).rootMultiplicity t = r*D := by
  have hp := Nat.mul_pos h.degrees.left_pos (lt_of_lt_of_le (lt_trans h.edge.pos h.edge.slope) h.edge.lower)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (slice U (r*B))
    (degree_ne_of_natDegree_ne (n := 0) (by rw [hd]; exact hp.ne'))
  have ht' : t ≠ 0 := by
    intro he
    rw [IsRoot,he,h₀] at ht
    exact one_ne_zero ht
  have hn : slice U (r*B) ≠ 0 := fun he => one_ne_zero (by rw [← h₀,he,eval_zero])
  obtain ⟨T,hT⟩ := w.horizontal_data
  obtain ⟨α,_,ha,_,hf,_⟩ := hT.powers
  have hh := hco.dvd_of_dvd_mul_left (h.step_root (w.minimal.horizontal w.left) ha hf hT.ne t)
  have he := ho t ht'
  change (slice U (r*B)).rootMultiplicity t = (row (stripe P (r*B))).rootMultiplicity t at he
  rw [hf,map_mul,row_C,map_pow,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
    (pow_ne_zero _ hT.ne)),rootMultiplicity_C,order_pow hT.ne,zero_add] at he
  refine ⟨t,ht',le_antisymm ((order_le_degree _ t).trans_eq hd) ?_⟩
  exact Nat.le_of_dvd ((rootMultiplicity_pos hn).mpr ht) (by rw [he]; exact Nat.mul_dvd_mul_left r hh)

end J2.Poles
