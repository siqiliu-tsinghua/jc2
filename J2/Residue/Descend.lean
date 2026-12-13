module

public import J2.Residue.Two
public import J2.Cluster.Tree

/-! # Following a nonzero residue through a ramified split -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {v : K}
  {r s D c k a b i j N M l : ℕ} {L : Polynomial K}

theorem Chart.parent_index (h : Chart P Q r s D c k) : Cluster.Parent P r D k := by
  intro d e _ hh
  have ht := hh 0
  rw [row_order_zero,h.first.ord] at ht
  exact cancel_step h.rp ht

variable [IsAlgClosed K]

/-- A genuine pole in the parent at index `i` must come from one of the
actual root orders of the child column at index `j`. -/
theorem Residue.Value.descend (h : Value P Q (r*k) N i v) (hv : v ≠ 0)
    (hr : 0 < r) (hk : 0 < k) (t : Tie P Q r s k a b) (w : Split P Q H r s k a b)
    (hj : j+a*(s*k) = b*i+a*(r*k-1)) (hn : a*(r*k)+(a*(s*k)+M) ≤ b*N) (hi : j < M) :
    ∃ (z u : K) (m : ℕ), u ≠ 0 ∧ 0 < m ∧ (col H).rootMultiplicity z = m ∧
      Value (centerFace (inward a b) (-((a:ℤ)*↑(r*k:ℕ))) 1 z P)
        (centerFace (inward a b) (-((a:ℤ)*↑(s*k:ℕ))) 1 z Q) (r*m) M j u := by
  have hm := Nat.mul_pos hr hk
  obtain ⟨B,R,hB,hR⟩ := h.next hm t.ap t.bp t.first t.second hj hn
  obtain ⟨z,m,U,W,hp,_,he,hU,hW,hn'⟩ := hB.pole hm hi (hR.trans_ne hv)
  obtain ⟨α,_,hα,_,hf,_⟩ := w.powers
  have hh := w.col_ne t.bp
  rw [t.first.border_reindex] at he
  change (col (front _ _ _ _)).rootMultiplicity z = _ at he
  rw [hf,map_mul,col_C,map_pow,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero r hh)),
    rootMultiplicity_C,zero_add,order_pow hh] at he
  subst m
  exact ⟨z,_,_,hn',Nat.pos_of_mul_pos_left hp,rfl,U,W,hU,hW,rfl⟩

variable [CharZero K]

omit [IsAlgClosed K] in
theorem Orbits.order_of_singleton {f : Polynomial K}
    (ho : Orbits (GD.unitLeading f) L b (f.rootMultiplicity 0))
    (hf : f ≠ 0) (hz : f.rootMultiplicity 0 = 0) (hl : Opposite.masses L = [l])
    {z : K} (hp : 0 < f.rootMultiplicity z) : f.rootMultiplicity z = l := by
  have hne : z ≠ 0 := fun h => by subst z; omega
  have he := ho.order hne
  rw [GD.unit_order hf] at he
  have hm : f.rootMultiplicity z ∈ Opposite.masses L :=
    (Opposite.masses_mem _).mpr ⟨_,(GD.root_mem ho.ne).mpr (he ▸ hp),he.symm⟩
  simpa [hl] using hm

end J2
