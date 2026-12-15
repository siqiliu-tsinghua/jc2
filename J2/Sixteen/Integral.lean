module

public import J2.Sixteen.Column
public import J2.MovingSeven.Column

/-! # All six integral splits reduce to one or two moving sevenfold centers -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

def Seven (j : ℕ) (l : List ℕ) : Prop :=
  (j = 7 ∨ 7 ∈ l) ∧ (j ≤ 1 ∨ j = 7) ∧ ∀ i ∈ l, i ≤ 1 ∨ i = 7

theorem seven (t : Column P Q R f J b) (u : Tie P Q 2 3 16 1 1)
    (c : Cut 2 3 20 4 16 1 1 4 3) (s : Split P Q H 2 3 16 1 1)
    (ho : Orbits (GD.unitLeading (col H)) L 1 k) (hs : Seven k (Opposite.masses L)) :
    False := by
  obtain ⟨α,β,j,hα,_,hf⟩ := normalized_child (t.at_zero t.root (by decide)) u c s
  let g := GD.unitLeading (col H)
  obtain ⟨w,hw⟩ : ∃ w : K, g.rootMultiplicity w = 7 := by
    rcases hs.1 with h₀|hm
    · exact ⟨0,ho.order_zero.trans h₀⟩
    obtain ⟨z,_,hz⟩ := Cluster.realize (s.col_ne u.bp) ho hm
    exact ⟨z,(GD.unit_order (s.col_ne u.bp) z).trans hz⟩
  let G := g.comp (X+C w)
  have ht : MovingSeven.Column (center w (MvPolynomial.C α*focus 1 1 32 P))
      (center w (MvPolynomial.C β*focus 1 1 48 Q)) G j := by
    have he (x : K) : G.rootMultiplicity x = g.rootMultiplicity (x+w) := by
      rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    refine ⟨hf.translate w,by rw [he,zero_add,hw],?_⟩
    intro x
    rw [he]
    by_cases hx : x+w = 0
    · rw [hx,ho.order_zero]; exact hs.2.1
    rw [ho.order hx]
    by_cases hh : L.rootMultiplicity ((x+w)^1) ≤ 1
    · exact Or.inl hh
    exact hs.2.2 _ ((Opposite.masses_mem L).mpr
      ⟨_,(GD.root_mem ho.ne).mpr (by omega : 0 < L.rootMultiplicity ((x+w)^1)),rfl⟩)
  have hn : Nested P Q 32 48 (fun U V => MovingSeven.Column U V G j) := by
    refine ⟨by simpa using u.first,by simpa using u.second,α,β,w,hα,?_⟩
    simpa only [child,center,map_mul,subst_C] using ht
  have hstable : Stable (fun U V => MovingSeven.Column U V G j) :=
    fun _ hi h => ⟨h.toFace.shear _ hi,h.root,h.orders⟩
  obtain ⟨U,V,h,hU,hV⟩ := CoverTilt.parent_rows t.parent hn hstable
    (N := 100) (j := 4) (fun h => h.nonzero) (i := 21) rfl rfl (d := 8) rfl (e := 12) rfl
  apply h.impossible hU.cap hV.cap (inv_ne_zero t.other) (hU.center (by decide) t.other _ t.rim)
  rw [h.first]
  simpa only [natDegree_pow,h.degree] using (h.monic.pow 2).coeff_natDegree

end J2.Sixteen
