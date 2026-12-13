module

public import J2.Good.Plane

/-! # Reduction commutes with polynomial substitution and preserves weight bounds -/

@[expose] public section
noncomputable section
namespace J2.Good
open MvPolynomial IsLocalRing

theorem map_subst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P Q F : Plane R) :
    MvPolynomial.map f (subst P Q F) =
      subst (MvPolynomial.map f P) (MvPolynomial.map f Q) (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,map_mul,ih]
    fin_cases i <;> simp [subst]

namespace RedPlane

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q F : Plane K}
  {U V W : Plane (ResidueField A)} {w : Weight} {d : ℤ}

theorem second (A : ValuationSubring K) : RedPlane A (y K) (y (ResidueField A)) :=
  ⟨y A,map_X _ _,map_X _ _⟩

theorem add (h : RedPlane A P U) (g : RedPlane A Q V) : RedPlane A (P+Q) (U+V) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,map_add _ _ _,map_add _ _ _⟩

theorem substitute (h : RedPlane A F W) (hp : RedPlane A P U) (hq : RedPlane A Q V) :
    RedPlane A (subst P Q F) (subst U V W) := by
  obtain ⟨f,rfl,rfl⟩ := h
  obtain ⟨p,rfl,rfl⟩ := hp
  obtain ⟨q,rfl,rfl⟩ := hq
  exact ⟨subst p q f,map_subst _ _ _ _,map_subst _ _ _ _⟩

theorem bound (h : RedPlane A P U) (hw : Bound w P d) : Bound w U d := by
  intro m hm
  apply hw m
  rw [mem_support_iff]
  have hc := h.coeff (m 0) (m 1)
  rw [entry,entry,idx_eta] at hc
  exact hc.ne (mem_support_iff.mp hm)

theorem zero_entry (h : RedPlane A P U) {i j : ℕ} (he : entry P i j = 0) :
    entry U i j = 0 := by
  have hc := h.coeff i j
  rw [he] at hc
  exact hc.unique (Red.zero A)

end RedPlane
end J2.Good
