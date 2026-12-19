module

public import J2.ThreeEightyNine.EightThree
import J2.Minors.Capacity

/-! # The two outer roots of order eighteen cannot carry three rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical

namespace Three

theorem no_five (g : Three P Q R T f J 2 5) : False := by
  have s := g.split
  obtain ⟨a,ha,ha'⟩ := s.large g.toBoard g.rows g.lead (by decide)
  have ho : (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity 0 = 6 := by have := s.order; omega
  have htop : Top (dir ↑(2:ℕ) 1) P 66 :=
    top_of_mem (by simpa [Level] using s.level) g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨W,hW⟩ := face_orbits (p:=2) (by decide) htop
  have hd := s.level.faceCol_degree g.toBoard.orders.2.vertex (by decide) (by decide)
  simp only [dir_one,mul_one,Nat.cast_ofNat] at hd
  have ht := hW.total
  erw [ho,hd] at ht
  have hu : Bound (dir ↑(2:ℕ) 1) P 66 := s.level
  have hc (z : K) : 3*(border (reindex (dir ↑(2:ℕ) 1) 66 1 P)).rootMultiplicity z ≤ 66-6*2 := by
    rw [hu.border_reindex]
    change 3*(faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z ≤ 66-6*2
    by_cases hz : z = 0
    · rw [hz,ho]; decide
    have := s.double g.toBoard hz
    omega
  obtain ⟨i,F,c,V,M,t,hs,hc',hi,hm,he⟩ :=
    s.tilt g.toBoard g.rows g.lead (by decide) (by decide)
  have hcard : 3 ≤ ({a,-a} : Finset K).card := by
    apply t.capacity (n:=3) (by decide) (by decide) hs hc' hi (I:=Fin.val) (J:=Fin.val)
      (fun r => by omega) (fun r => by omega) hm he hc hc
    intro z _ hz'
    rw [hu.border_reindex] at hz'
    change 66-6*2 ≤ 3*(faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z at hz'
    have hz : z ≠ 0 := by intro h; rw [h,ho] at hz'; omega
    rw [Finset.mem_insert,Finset.mem_singleton]
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    by_contra hne
    rw [hW.order ha] at ha'
    rw [hW.order hz] at hz'
    have := Cover.two_orders hW.ne hne
    omega
  have := Finset.card_insert_le a ({-a} : Finset K)
  rw [Finset.card_singleton] at this
  omega

theorem cases (g : Three P Q R T f J p n) :
    (p = 2 ∧ (n = 3 ∨ n = 4)) ∨ (p = 5 ∧ n = 2) := by
  rcases g.remaining with ⟨rfl,hl,hu⟩|h
  · by_cases he : n = 5
    · subst n; exact g.no_five.elim
    omega
  exact .inr h

end Three

end J2.ThreeEightyNine.Eights
