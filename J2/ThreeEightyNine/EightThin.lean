module

public import J2.ThreeEightyNine.EightDerivative
public import J2.Minors.TwoRates

/-! # Fourth minors with three exterior roots of multiplicity eighteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical

/-- The exterior double orbit has multiplicity eighteen at each of its
two points. The central root also has multiplicity eighteen. -/
def Thin (P : Plane K) : Prop :=
  ∀ z, (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z ≤ 18

namespace Three

theorem thin_sites (g : Three P Q R T f J 2 4) :
    ∃ S : Finset K, S.card ≤ 3 ∧
      ∀ z, (faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z ≤ 6 ∨ z ∈ S := by
  have s := g.split
  obtain ⟨u,hu,hu'⟩ := s.large g.toBoard g.rows g.lead (by decide)
  have ht : Top (dir ↑(2:ℕ) 1) P 66 :=
    top_of_mem (by simpa [Level] using s.level) g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨W,hW⟩ := face_orbits (p:=2) (by decide) ht
  have hd := s.level.faceCol_degree g.toBoard.orders.2.vertex (by decide) (by decide)
  norm_num at hd
  have hm := hW.total
  have ho := s.order
  norm_num at hm ho
  rw [hd] at hm
  refine ⟨{0,u,-u},?_,?_⟩
  · have h₁ := Finset.card_insert_le (0:K) ({u,-u} : Finset K)
    have h₂ := Finset.card_insert_le u ({-u} : Finset K)
    rw [Finset.card_singleton] at h₂
    omega
  intro z
  by_cases hz : z = 0
  · right; simp [hz]
  by_cases he : z^2 = u^2
  · right; exact Finset.mem_insert_of_mem (by
      rw [Finset.mem_insert,Finset.mem_singleton];exact sq_eq_sq_iff_eq_or_eq_neg.mp he)
  left
  rw [hW.order hu] at hu'
  rw [hW.order hz]
  have := Cover.two_orders hW.ne he
  omega

theorem fourth (g : Three P Q R T f J 2 4) (h : Thin P)
    (I D : Fin 4 → ℕ) (he : (∑ r, I r) + (∑ s, D s) ≤ 15) :
    (block (forward T 66) I D).det.coeff 13 = 0 := by
  by_contra hn
  have ht : Residue.Table P Q R 66 99 4 := g.table
  have hI (r) : I r ≤ 15 := by
    have := Finset.single_le_sum (f:=I) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hD (s) : D s ≤ 15 := by
    have := Finset.single_le_sum (f:=D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  obtain ⟨i,M,t,hi,hM⟩ := Minors.outside ht g.rows (k:=136) (by decide) (a:=1)
    g.split.level (u:=7) (by decide) (by decide) hI hD (i:=13)
    (j:=531+((∑ r, I r)+(∑ s, D s))*4) (by omega) hn 100000
  obtain ⟨S,hS,hs⟩ := g.thin_sites
  have hb : Bound (dir ↑(2:ℕ) 1) P 66 := g.split.level
  norm_num at t hb
  have hsrc := MomentOrder.ratio_of_source g.exterior_source
  have ho := t.two_rates (by decide) hsrc (by decide) (by omega) hI hD hM
    (n:=3) (b:=6) (S:=S) (by decide) (fun z => by
      rw [hb.border_reindex]; have := h z
      change 3*(faceCol (dir ↑(2:ℕ) 1) 66 P).rootMultiplicity z ≤ _
      omega)
    (fun z _ => by
      rw [hb.border_reindex]
      exact (hs z).imp_left fun h' => Nat.mul_le_mul_left 9 h')
  omega

end Three

end J2.ThreeEightyNine.Eights
