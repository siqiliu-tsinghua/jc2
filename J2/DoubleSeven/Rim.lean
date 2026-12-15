module

public import J2.DoubleSeven.Prune
public import J2.Local.Diagonal

/-! # The two remaining exterior distributions have a common sixteenfold centre -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

abbrev rim (P : Plane K) := faceCol (dir 1 1) 40 P

structure Outer (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends Twin P Q R f J where
  boundP : Bound (dir 1 1) P 40
  boundQ : Bound (dir 1 1) Q 60

namespace Outer

theorem top (h : Outer P Q R f J) : Top (dir 1 1) P 40 :=
  top_of_mem h.boundP h.guides.2.vertex (by simp [wt_idx])

theorem degree_rim (h : Outer P Q R f J) : (rim P).natDegree = 40 := by
  simpa [rim] using (show Level (dir 1 1) P 40 from h.boundP).faceCol_degree
    h.guides.2.vertex (by decide) (by decide)

theorem orders (h : Outer P Q R f J) (z : K) : 8 ∣ (rim P).rootMultiplicity z :=
  h.guides.2.orders (by decide) (by decide) (by decide) h.top z

omit [CharZero K] [IsAlgClosed K] in
theorem shift (h : Outer P Q R f J) (z : K) :
    Outer (J2.tilt z P) (J2.tilt z Q) (J2.tilt z R) f J :=
  ⟨h.slide (by decide : 0 < 1) (by decide) z,
    h.boundP.tilt (by decide) z,h.boundQ.tilt (by decide) z⟩

theorem small (h : Outer P Q R f J) (z : K) : (rim P).rootMultiplicity z ≤ 24 := by
  have hn := h.top.faceCol_ne (by decide)
  have he : (rim (J2.tilt z P)).rootMultiplicity 0 = (rim P).rootMultiplicity z := by
    rw [rim,faceCol_tilt,order_comp hn (by rw [derivative_add,derivative_C]; simp)]
    simp [rim]
  have g := h.shift z
  have hu : (rim P).rootMultiplicity z ≤ 40 := (order_le_degree _ _).trans_eq h.degree_rim
  have h₁ := h.orders z
  have h₂ : (rim P).rootMultiplicity z ≠ 40 := fun hh => g.no_full g.top (he.trans hh)
  have h₃ : (rim P).rootMultiplicity z ≠ 32 := fun hh => g.no_large g.top (he.trans hh)
  omega

theorem sixteen (h : Outer P Q R f J) : ∃ z, (rim P).rootMultiplicity z = 16 := by
  obtain ⟨z,hz,hd⟩ := outer_face_pole (c := 3) h.equation h.jn rfl (by decide)
    (by decide) (by decide) h.top (by change 0 < (rim P).natDegree; rw [h.degree_rim]; decide)
    (fun z => (lt_of_le_of_lt (h.small z) (by rw [h.degree_rim]; decide)).ne)
  have hs := h.small z
  change 0 < (rim P).rootMultiplicity z at hz
  have hd' : (32:ℤ) ∣ 2*((rim P).rootMultiplicity z:ℤ) := by simpa [rim] using hd
  exact ⟨z,by omega⟩

theorem partner (h : Outer P Q R f J) (ho : (rim P).rootMultiplicity 0 = 16) :
    ∃ z : K, z ≠ 0 ∧ ((rim P).rootMultiplicity z = 16 ∨ (rim P).rootMultiplicity z = 24) := by
  obtain ⟨U,V,hu,_,s⟩ := h.project (k := 1) (l := 1) (d := 4) (i := 258)
    (by decide) h.boundP rfl (by decide) rfl
  change border U = rim P at hu
  change Projection U V 32 288 (-2) 258 at s
  by_contra! hh
  have hl := s.restrict (by decide) (by decide) (fun z hz => by
    rw [hu]
    have := hh z hz
    have := h.small z
    have := h.orders z
    norm_num
    omega) (by rw [hu,ho]; decide)
  rw [hu,ho] at hl
  exact absurd hl (by decide)

end Outer

theorem Twin.outer (h : Twin P Q R f J) :
    ∃ U V W, Outer U V W f J ∧ (rim U).rootMultiplicity 0 = 16 ∧
      ∃ z : K, z ≠ 0 ∧ ((rim U).rootMultiplicity z = 16 ∨ (rim U).rootMultiplicity z = 24) := by
  obtain ⟨U,V,W,g,hp,hq⟩ := h.diagonal
  have a : Outer U V W f J := ⟨g,hp,hq⟩
  obtain ⟨z,hz⟩ := a.sixteen
  have hb : (rim (J2.tilt z U)).rootMultiplicity 0 = 16 := by
    rw [rim,faceCol_tilt,order_comp (a.top.faceCol_ne (by decide))
      (by rw [derivative_add,derivative_C]; simp)]
    simpa [rim] using hz
  exact ⟨_,_,_,a.shift z,hb,(a.shift z).partner hb⟩

end J2.DoubleSeven
