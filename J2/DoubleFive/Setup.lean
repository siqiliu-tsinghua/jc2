module

public import J2.DoubleFive.Rows

/-! # Scaling the normalized expansions in the horizontal direction -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a b d j : K} {p q : ℕ × ℕ → K}

structure Realized (p q : ℕ × ℕ → K) (a b d j : K) : Prop where
  first : p (0,10) = 1
  second : q (0,12) = 1
  jn : j ≠ 0
  source : Source (expansion 5 a b d p) (expansion 6 a b d q) j

theorem ChartPair.realized (h : ChartPair P Q a b d j) :
    ∃ p q, Realized p q a b d j := by
  obtain ⟨p,rfl⟩ := h.left.built (by decide)
  obtain ⟨q,rfl⟩ := h.right.built (by decide)
  exact ⟨p,q,(expansion_first 5 a b d p).symm.trans h.first,
    (expansion_first 6 a b d q).symm.trans h.second,h.jn,h.source⟩

def stretch (u : K) (p : ℕ × ℕ → K) := fun z : ℕ × ℕ => p z * u^z.1

theorem dilate_expansion (e : ℕ) (a b d u : K) (p : ℕ × ℕ → K) :
    dilate u 1 1 (expansion e a b d p) =
      expansion e (a*u) (b*u^2) (d*u^3) (stretch u p) := by
  have hs (m : ℕ) : subst (C u*x K) (y K) (part a b d m) = part (a*u) (b*u^2) (d*u^3) m := by
    match m with
    | 0 | 1 => simp only [part,map_one,subst_y]
    | 2 | _+3 =>
      simp [part]; ring
  have ht : subst (C u*x K) (y K) (quad a b d) = quad (a*u) (b*u^2) (d*u^3) := by
    simp only [quad,map_one,map_mul,map_sub,map_add,map_pow,subst_C,subst_x,subst_y]
    ring
  simp only [dilate,expansion,map_one,one_mul,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [stretch,term,core,map_mul,map_pow,subst_C,subst_x,hs,ht]
  ring

theorem Realized.scale (h : Realized p q a b d j) {u : K} (hu : u ≠ 0) :
    Realized (stretch u p) (stretch u q) (a*u) (b*u^2) (d*u^3) (j*u^30) := by
  refine ⟨by simp [stretch,h.first],by simp [stretch,h.second],mul_ne_zero h.jn (pow_ne_zero _ hu),?_⟩
  obtain ⟨W,hW⟩ := h.source
  refine ⟨C (u^33)*subst (C u*x K) (y K) W,?_⟩
  rw [← dilate_expansion,← dilate_expansion,localJac_dilate_eq,hW]
  simp only [map_mul,map_one,one_mul,map_add,map_pow,subst_C,subst_x,subst_y]
  ring

end J2.DoubleFive
