module

public import J2.Split360.Board
public import J2.CommonRow.Compatible
public import J2.CommonRow.Arc

/-! # Index of the first correction along the heavy horizontal split -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Cluster CommonRow

theorem choices15 : live 3 4 15 1 5 0 1 35 = [⟨2,5,5,3,0,[7]⟩] := by decide +kernel

theorem index15 (h : Face 3 4 15 1 75 P Q f J) (h₀ : f.rootMultiplicity 0 = 35)
    (he : f.rootMultiplicity e = 5) :
    Index 3 4 15 104 P Q f 96 := by
  obtain ⟨i,hi⟩ := index h (z := 0) (by rw [h₀];decide) (by rw [h₀];decide)
  have hm := h.chart h₀ (by decide)
  obtain ⟨H,L,t,u,w,_,ho,hl⟩ := unique_split hm
    (parent_of_order (n := 5) h.left.le h.monic.ne_zero h.first (w := e) (by rw [he]) _)
    (by decide) choices15 (by decide)
  obtain ⟨y,_,hh⟩ := Cluster.realize (w.col_ne t.bp) ho (show 7 ∈ Opposite.masses L by rw [hl];simp)
  have hx := hi.exact_of_split h₀ .refl hm t u w (w := y) (by rw [hh];decide)
    (by rw [hh];decide) (by rw [hh];decide)
  rwa [show i = 96 by omega] at hi

theorem arc15 (h : Face 3 4 15 1 75 P Q f J) (h₀ : f.rootMultiplicity 0 = 35)
    (he : f.rootMultiplicity e = 5) :
    ∃ p : K[X], p.eval 0 = e ∧ Light.Deep 3 45 (translateY p P) ∧
      Light.Deep 3 60 (translateY p Q) := by
  have hi := index15 h h₀ he
  apply hi.light_arc (L := 3) (by decide) h he (by decide) rfl (by decide)
  intro a b m t hb ha hl hm hM hd ht hT he hd'
  have he' : t = 15 := by omega
  rw [he'] at hT
  have hb' : b = 1 := by omega
  subst b
  have ha' : a = 2 := by omega
  subst a
  norm_num at hd'
  omega

end J2.Split360
