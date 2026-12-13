module

public import J2.Good.Root
public import J2.Coefficients.Plane
public import J2.Local.Bracket

/-! # Reducing a plane polynomial and its local bracket -/

@[expose] public section
noncomputable section
namespace J2.Good
open IsLocalRing MvPolynomial

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K}
    {U V : Plane (ResidueField A)} {u : K} {a b : ResidueField A}

theorem Red.unique (h : Red A u a) (g : Red A u b) : a = b := by
  rw [← h.read h.mem,← g.read h.mem]

theorem Red.exists_of_mem (h : u ∈ A) : ∃ a, Red A u a :=
  ⟨residue A ⟨u,h⟩,⟨u,h⟩,rfl,rfl⟩

def RedPlane (A : ValuationSubring K) (P : Plane K) (U : Plane (ResidueField A)) : Prop :=
  ∃ W : Plane A, MvPolynomial.map A.subtype W = P ∧ MvPolynomial.map (residue A) W = U

namespace RedPlane

theorem of_entry (h : ∀ i j, entry P i j ∈ A) : ∃ U, RedPlane A P U := by
  have hr : P ∈ Set.range (MvPolynomial.map A.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hc
    have hm := h (m 0) (m 1)
    rw [entry,idx_eta] at hm
    exact ⟨⟨_,hm⟩,rfl⟩
  obtain ⟨W,rfl⟩ := hr
  exact ⟨_,W,rfl,rfl⟩

theorem coeff (g : RedPlane A P U) (i j : ℕ) : Red A (entry P i j) (entry U i j) := by
  obtain ⟨W,rfl,rfl⟩ := g
  rw [entry,entry,coeff_map,coeff_map]
  exact ⟨_,rfl,rfl⟩

theorem unique (h : RedPlane A P U) (g : RedPlane A P V) : U = V := by
  obtain ⟨W,rfl,rfl⟩ := h
  obtain ⟨T,he,rfl⟩ := g
  rw [MvPolynomial.map_injective _ A.subtype_injective he]

theorem constant (h : Red A u a) : RedPlane A (C u) (C a) := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact ⟨C c,map_C _ _,map_C _ _⟩

theorem first (A : ValuationSubring K) : RedPlane A (x K) (x (ResidueField A)) :=
  ⟨x A,map_X _ _,map_X _ _⟩

theorem one (A : ValuationSubring K) : RedPlane A 1 1 := ⟨1,map_one _,map_one _⟩

theorem sub (h : RedPlane A P U) (g : RedPlane A Q V) : RedPlane A (P-Q) (U-V) := by
  obtain ⟨W,rfl,rfl⟩ := h
  obtain ⟨T,rfl,rfl⟩ := g
  exact ⟨W-T,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : RedPlane A P U) (g : RedPlane A Q V) : RedPlane A (P*Q) (U*V) := by
  obtain ⟨W,rfl,rfl⟩ := h
  obtain ⟨T,rfl,rfl⟩ := g
  exact ⟨W*T,map_mul _ _ _,map_mul _ _ _⟩

theorem pow (h : RedPlane A P U) (n : ℕ) : RedPlane A (P^n) (U^n) := by
  obtain ⟨W,rfl,rfl⟩ := h
  exact ⟨W^n,map_pow _ _ _,map_pow _ _ _⟩

theorem deriv (h : RedPlane A P U) (i : Fin 2) : RedPlane A (pderiv i P) (pderiv i U) := by
  obtain ⟨W,rfl,rfl⟩ := h
  exact ⟨pderiv i W,pderiv_map.symm,pderiv_map.symm⟩

theorem radial (h : RedPlane A P U) (E : ℤ) :
    RedPlane A (J2.radial E P) (J2.radial E U) := by
  have he : RedPlane A (E:Plane K) (E:Plane (ResidueField A)) := ⟨E,map_intCast _ _,map_intCast _ _⟩
  exact (he.mul h).sub ((first A).mul (h.deriv _))

theorem bracket (h : RedPlane A P U) (g : RedPlane A Q V) (E F : ℤ) :
    RedPlane A (localJac E F P Q) (localJac E F U V) :=
  ((h.radial E).mul (g.deriv 1)).sub ((h.deriv 1).mul (g.radial F))

end RedPlane
end J2.Good
