module

public import J2.Small360.Twenty
public import J2.Small360.Matrix

/-! # The eight light terminal routes at degree 360 -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
open Minors MomentOrder

theorem Frame.impossible (h : Frame P Q R f J D c B a v) : False := by
  have ht := h.data.table
  choose T hT using moment_table ht (by have := h.setup.level; omega) (by have := h.setup.ap; omega)
  rcases h.setup with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have hs := h.sharp (d := 5) (forward_table hT) rfl
    have hh := ht.source h.data.source (by decide) (E' := 480) rfl (F' := 720) rfl
    have hd := principal_degree ht hT (by decide) (k := 304) rfl (ratio_of_source hh)
      (by decide) (h := 5+1) (d := 378) (N := 2394) (by rw [principal_indices]) (by decide)
    exact absurd ((le_natDegree_of_ne_zero hs.2).trans hd) (by decide)
  · have hs := h.sharp (d := 7) (forward_table hT) rfl
    have hh := ht.source h.data.source (by decide) (E' := 720) rfl (F' := 1080) rfl
    have hd := principal_degree ht hT (by decide) (k := 399) rfl (ratio_of_source hh)
      (by decide) (h := 7+1) (d := 224) (N := 4256) (by rw [principal_indices]) (by decide)
    exact absurd ((le_natDegree_of_ne_zero hs.2).trans hd) (by decide)

  have hs := h.sharp (d := 7) (forward_table hT) rfl
  have hh := ht.source h.data.source (by decide) (E' := 260) rfl (F' := 390) rfl
  have hd := principal_degree ht hT (by decide) (k := 147) rfl (ratio_of_source hh)
    (by decide) (h := 7+1) (d := 112) (N := 1568) (by rw [principal_indices]) (by decide)
  exact absurd ((le_natDegree_of_ne_zero hs.2).trans hd) (by decide)

theorem pair (g : Routed P Q H z 2 3 105 15 20 5 5 1 5 4 k
    ⟨105,15,[(⟨105,15,17,2,15⟩,[5])]⟩) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨T,l,t,s,hn,ht⟩ := UnitGap.point h.head (i := 5) (by simp)
  have he : 15 = 5+2*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q T 2 3 120 105 15 20 5 17 2 5 45 15 at s
  have hc : Setup 45 15 15 7 2 := .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,_,_,_,hf⟩ := frame_of g hk s hn ht hc rfl rfl rfl
  exact hf.impossible

theorem trio (g : Routed P Q H z 2 3 100 20 20 5 5 1 5 4 k
    ⟨100,20,[(⟨100,20,16,3,20⟩,[5])]⟩) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨T,l,t,s,hn,ht⟩ := UnitGap.point h.head (i := 5) (by simp)
  have he : 20 = 5+3*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q T 2 3 120 100 20 20 5 16 3 5 20 13 at s
  have hc : Setup 20 13 20 1 3 := .inr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,hf⟩ := frame_of g hk s hn ht hc rfl rfl rfl
  exact hf.impossible

theorem track1 (g : Routed P Q H z 2 3 105 15 20 5 5 1 5 4 2
    ⟨105,15,[(⟨105,15,17,2,15⟩,[5])]⟩) : False := by
  exact pair g (.inl rfl)

theorem track2 (g : Routed P Q H z 2 3 100 20 20 5 5 1 5 4 2
    ⟨100,20,[(⟨100,20,16,3,20⟩,[5])]⟩) : False := by
  exact trio g (.inl rfl)

theorem track3 (g : Routed P Q H z 2 3 105 15 20 5 5 1 5 4 3
    ⟨105,15,[(⟨105,15,17,2,15⟩,[5])]⟩) : False := by
  exact pair g (.inr rfl)

theorem track4 (g : Routed P Q H z 2 3 100 20 20 5 5 1 5 4 3
    ⟨100,20,[(⟨100,20,16,3,20⟩,[5])]⟩) : False := by
  exact trio g (.inr rfl)

end J2.Small360
