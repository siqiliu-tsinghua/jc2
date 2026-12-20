module

public import J2.ThreeEightyNine.EightRay
public import J2.ThreeEightyNine.EightThick

/-! # Two exterior points and the central point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

abbrev left2 (P : Plane K) := reindex (dir (↑(2:ℕ)) 1) 66 1 P

abbrev right2 (Q : Plane K) := zoom 7 2 (invert 4 99 Q)

structure Twin (P Q R : Plane K) (T : ℕ → Plane K) (f : K[X]) (J A : K) (n : ℕ) : Prop
    extends Three P Q R T f J 2 n where
  ne : A ≠ 0
  outer : ∀ z : K, z ≠ 0 → 0 < (border (left2 P)).rootMultiplicity z →
    z^2 = A ∧ (border (left2 P)).rootMultiplicity z = 6*n

theorem Three.twin (g : Three P Q R T f J 2 n) (hn : n = 3 ∨ n = 4) :
    ∃ A, Twin P Q R T f J A n := by
  have s := g.split
  have hb : Bound (dir (↑(2:ℕ)) 1) P 66 := s.level
  have ht : Top (dir (↑(2:ℕ)) 1) P 66 :=
    top_of_mem hb g.toBoard.orders.2.vertex (by simp [wt_idx])
  have hlarge : ∃ u ≠ (0:K), 6*n ≤ (faceCol (dir (↑(2:ℕ)) 1) 66 P).rootMultiplicity u := by
    rcases hn with rfl|rfl
    · obtain ⟨u,hu,hm⟩ := s.large g.toBoard g.rows g.lead (by decide)
      exact ⟨u,hu,by omega⟩
    · have h := g.not_thin
      unfold Thin at h
      push Not at h
      obtain ⟨u,hu⟩ := h
      have hd := g.toBoard.orders.2.orders (by simp : 0 < dir (↑(2:ℕ)) 1 1)
        (by simp) (by norm_num) ht u
      refine ⟨u,?_,by omega⟩
      rintro rfl
      have := s.order
      omega
  obtain ⟨u,hu,hu'⟩ := hlarge
  obtain ⟨W,hW⟩ := face_orbits (p:=2) (by decide) ht
  have hd := s.level.faceCol_degree g.toBoard.orders.2.vertex (by decide) (by decide)
  norm_num at hd
  have hm := hW.total
  have ho := s.order
  norm_num at hm ho
  rw [hd] at hm
  have hw : W.natDegree = 6*n := by omega
  refine ⟨u^2,g,pow_ne_zero _ hu,?_⟩
  intro z hz hz'
  unfold left2 at hz' ⊢
  rw [hb.border_reindex] at hz' ⊢
  change 0 < (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z at hz'
  change z^2 = u^2 ∧ (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z = 6*n
  rw [hW.order hu] at hu'
  rw [hW.order hz] at hz' ⊢
  have he : z^2 = u^2 := by
    by_contra hn'
    have := Cover.two_orders hW.ne hn'
    omega
  rw [he]
  have := order_le_degree W (u^2)
  exact ⟨rfl,by omega⟩

namespace Twin

omit [CharZero K] [IsAlgClosed K] in
theorem source (g : Twin P Q R T f J A n) :
    Source (left2 P) (right2 Q) 54 774 (-3) := g.toThree.exterior_source

omit [CharZero K] [IsAlgClosed K] in
theorem origin (g : Twin P Q R T f J A n) :
    (border (left2 P)).rootMultiplicity 0 + 12*n = 66 := by
  have hb : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  unfold left2
  rw [hb.border_reindex]
  change (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity 0 + 12*n = 66
  have := g.split.order
  omega

theorem boundary (g : Twin P Q R T f J A n) (r : ℕ) :
    entry (T (2*r+2)) (3+r) 65 = A^r * entry (T 2) 3 65 := by
  have hb : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  have h := g.toThree.geometric_of (A:=A) (by
    intro z hz hh
    apply (g.outer z hz _).1
    unfold left2
    rw [hb.border_reindex]
    change 0 < (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z
    omega)
  induction r with
  | zero => simp
  | succ r ih => rw [h,ih,pow_succ',mul_assoc]

end Twin

end J2.ThreeEightyNine.Eights
