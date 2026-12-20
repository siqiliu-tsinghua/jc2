module

public import J2.ThreeEightyNine.EightRay

/-! # Five conjugate poles of order twelve -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ}

abbrev left5 (P : Plane K) := reindex (dir (↑(5:ℕ)) 1) 66 1 P

abbrev right5 (Q : Plane K) := zoom 19 5 (invert 4 99 Q)

structure Five (P Q R : Plane K) (T : ℕ → Plane K) (f : K[X]) (J A : K) : Prop
    extends Three P Q R T f J 5 2 where
  ne : A ≠ 0
  outer : ∀ z : K, z ≠ 0 → 0 < (border (left5 P)).rootMultiplicity z →
    z^5 = A ∧ (border (left5 P)).rootMultiplicity z = 12

theorem Three.five (g : Three P Q R T f J 5 2) : ∃ A, Five P Q R T f J A := by
  have s := g.split
  obtain ⟨u,hu,hu'⟩ := s.large g.toBoard g.rows g.lead (by decide)
  have hx : 0 < dir (↑(5:ℕ)) 1 0 := by simp
  have hb : Bound (dir (↑(5:ℕ)) 1) P 66 := s.level
  have ht : Top (dir (↑(5:ℕ)) 1) P 66 :=
    top_of_mem hb g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨W,hW⟩ := face_orbits s.pos ht
  have hd := s.level.faceCol_degree g.toBoard.orders.2.vertex hx (by simp)
  norm_num at hd
  change (faceCol (dir (↑(5:ℕ)) 1) 66 P).natDegree = 66 at hd
  have hm := hW.total
  rw [hd] at hm
  have ho := s.order
  have hw : W.natDegree = 12 := by omega
  refine ⟨u^5,g,pow_ne_zero _ hu,?_⟩
  intro z hz hz'
  unfold left5 at hz' ⊢
  rw [hb.border_reindex] at hz' ⊢
  change 0 < (faceCol (dir (↑(5:ℕ)) 1) 66 P).rootMultiplicity z at hz'
  change z^5 = u^5 ∧ (faceCol (dir (↑(5:ℕ)) 1) 66 P).rootMultiplicity z = 12
  rw [hW.order hu] at hu'
  rw [hW.order hz] at hz' ⊢
  have hcap := s.cap g.toBoard hu
  rw [hW.order hu] at hcap
  have he : z^5 = u^5 := by
    by_contra hn
    have := Cover.two_orders hW.ne hn
    omega
  rw [he]
  exact ⟨rfl,by omega⟩

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem source (g : Five P Q R T f J A) :
    Source (left5 P) (right5 Q) 36 1935 (-9) := g.exterior_source

omit [CharZero K] [IsAlgClosed K] in
theorem six (g : Five P Q R T f J A) : (border (left5 P)).rootMultiplicity 0 = 6 := by
  have hb : Bound (dir (↑(5:ℕ)) 1) P 66 := g.split.level
  unfold left5
  rw [hb.border_reindex]
  change (faceCol (dir (↑(5:ℕ)) 1) 66 P).rootMultiplicity 0 = 6
  have := g.split.order
  omega

theorem boundary (g : Five P Q R T f J A) (r : ℕ) :
    entry (T (5*r+2)) (3+r) 65 = A^r * entry (T 2) 3 65 := by
  have hb : Bound (dir (↑(5:ℕ)) 1) P 66 := g.split.level
  have h := g.toThree.geometric_of (A:=A) (by
    intro z hz hh
    apply (g.outer z hz _).1
    unfold left5
    rw [hb.border_reindex]
    change 0 < (faceCol (dir (↑(5:ℕ)) 1) 66 P).rootMultiplicity z
    omega)
  induction r with
  | zero => simp
  | succ r ih => rw [h,ih,pow_succ',mul_assoc]

end Five

end J2.ThreeEightyNine.Eights
