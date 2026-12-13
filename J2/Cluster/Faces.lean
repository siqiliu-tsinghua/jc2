module

public import J2.Cluster.Tree

/-! # The same test at every orbit of a positive side -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2
open Opposite

namespace Cluster

def good (r s D c p : ℕ) (l : List ℕ) :=
  l.all fun i => decide (c*i < D) || tree r s i D c (GD.common D (p::l)) 0 1 i

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s D c u j p : ℕ} {α : K} {L κ S : Polynomial K}

theorem row_parent {w : Weight} {R : ℤ} (hr : 0 < r)
    (ho : GD.Positions c D u j p (row H) L κ) (hn : row H ≠ 0)
    (hb : Bound w P R) (hα : α ≠ 0) (he : face w R P = MvPolynomial.C α * H^r) (z : K) :
    Parent (centerFace w R 0 z P) r D (GD.common D (p :: masses L)) := by
  apply of_orbits hn hr hα z _ ho.orbits
  rw [centerFace,border_subst,hb.border_reindex,profile_zero,he,map_mul,map_pow,
    row_C,map_add,border_y,border_C,mul_comp,C_comp,pow_comp]

theorem all (hr : 0 < r) (ho : GD.Positions c D u j p (row H) L κ) {t : K}
    (hs : Clock c D (row H) S t) {w : Weight} {R T : ℤ}
    (hb : Bound w P R) (hα : α ≠ 0) (he : face w R P = MvPolynomial.C α * H^r)
    (ht : ∀ (z : K) (i : ℕ), z ≠ 0 → (row H).rootMultiplicity z = i → D < c*i →
      Chart (centerFace w R 0 z P) (centerFace w T 0 z Q) r s D c i) :
    good r s D c p (masses L) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨z,hz,hm⟩ := ho.orders hs.nz hi
  have hn := hs.no_resonance z
  rw [hm] at hn
  rw [Bool.or_eq_true,decide_eq_true_eq]
  rcases hn.lt_or_gt with hl|hl
  · exact .inl hl
  exact .inr (check (ht z i hz hm hl) (row_parent hr ho hs.nz hb hα he z)
    (grid_one _) (grid_one _) le_rfl)

end Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s g M B u v D c k : ℕ} {L κ : Polynomial K} {z : K}

theorem Branch.good (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ) :
    Cluster.good r s D c ((row H).rootMultiplicity 0) (masses L) = true := by
  obtain ⟨_,hs⟩ := h.row_clock
  obtain ⟨_,_,hp,_,he,_⟩ := h.powers
  exact Cluster.all (Q := Q) (T := (↑(s*D:ℕ))) h.degrees.left_pos ho hs h.leading_left.bound
    hp he (fun _ _ ha hi hh => (h.reroot ha hi hh).chart)

end J2
