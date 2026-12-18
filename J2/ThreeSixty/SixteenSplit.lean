module

public import J2.Sixteen.Cases

/-! # Excluding integral and seventh slopes with the first coefficient alone -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Cluster Sixteen
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {k : ℕ} {L : K[X]}

private theorem moving (t : Chart P Q 2 3 20 4 16)
    (hv : Value P Q 32 512 21 0) (u : Tie P Q 2 3 16 1 1)
    (c : Cut 2 3 20 4 16 1 1 4 3) (s : Split P Q H 2 3 16 1 1)
    (ho : Orbits (GD.unitLeading (col H)) L 1 k) (hs : Seven k (Opposite.masses L)) :
    False := by
  obtain ⟨α,β,j,hα,_,hf⟩ := normalized_child t u c s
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
  exact hn.nonzero (N := 100) (j := 4) (fun h => h.nonzero) hv (by decide) rfl (by decide)

private def survivesSixteen (u : Choice) : Bool :=
  decide ((u.a = 1 ∧ u.b = 1 ∧ u.d = 4 ∧ u.e = 3 ∧
    (u.zero = 7 ∨ 7 ∈ u.orders) ∧ (u.zero ≤ 1 ∨ u.zero = 7) ∧
      ∀ i ∈ u.orders, i ≤ 1 ∨ i = 7) ∨
    (u.a = 6 ∧ u.b = 7 ∧ u.d = 44 ∧ u.e = 22 ∧ u.zero = 9 ∧ u.orders = [1]) ∨
    (u.a = 6 ∧ u.b = 5 ∧ u.d = 4 ∧ u.e = 14 ∧ u.zero = 1 ∧
      (u.orders = [1,1,1] ∨ u.orders = [2,1])))

private theorem sixteenChoices : (live 2 3 20 4 20 0 1 16).all survivesSixteen = true := by
  decide +kernel

theorem reachesFifth (w : Chart P Q 2 3 20 4 16) (hv : Value P Q 32 512 21 0) :
    ∃ u : K, ∃ H : Plane K, ∃ L : K[X],
      Chart (subst (x K) (shiftY 1 u) P) (subst (x K) (shiftY 1 u) Q) 2 3 20 4 16 ∧
      OnSlope (subst (x K) (shiftY 1 u) P) (subst (x K) (shiftY 1 u) Q) H 5 4 14 ∧
      Orbits (GD.unitLeading (col H)) L 5 1 ∧ fifthOrders (Opposite.masses L) := by
  obtain ⟨U,V,a,k,d,e,path,g,t,c,he|⟨hlt,G,s,hm⟩⟩ :=
    w.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 20) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  have ht := List.all_eq_true.mp sixteenChoices _ hL
  simp only [survivesSixteen,decide_eq_true_eq] at ht
  rcases ht with ⟨rfl,rfl,rfl,rfl,hs⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    exact (moving w hv t c s ho hs).elim
  · obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
    rw [h₀] at ho
    obtain ⟨α,β,J',ha,_,s⟩ := normalized_child w t c s
    have hi := hv.next (by decide) t.ap t.bp t.first t.second
      (j := 45) (M := 256) rfl (by decide)
    exact (ramified s ho hl (scaled_grid t.first α) (scaled_grid t.second β)
      (.inl (hi.scale_zero ha β))).elim
  obtain ⟨u,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  rw [h₀] at ho
  exact ⟨u,_,_,g,⟨t,c,s⟩,ho,hl⟩

end J2.ThreeSixty
