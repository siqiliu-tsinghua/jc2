module

public import J2.Poles.NestedSplit
public import J2.Residue.WeightedChild
public import J2.Residue.ChildDelay

/-! # A sixfold center separates into conjugate triples at slope three halves -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

structure Pair (P Q H : Plane K) (L : K[X]) : Prop where
  base : Chart P Q 2 3 10 3 6
  tie : Tie P Q 2 3 6 3 2
  cut : Cut 2 3 10 3 6 3 2 2 3
  split : Split P Q H 2 3 6 3 2
  orbit : Orbits (GD.unitLeading (col H)) L 2 0
  mass : Opposite.masses L = [3]

theorem pair (h : Chart P Q 2 3 10 3 6) :
    ∃ z H L, Pair (subst (x K) (shiftY 1 z) P) (subst (x K) (shiftY 1 z) Q) H L := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 10) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 10 3 10 0 1 6 = [⟨3,2,2,3,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  obtain ⟨z,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  rw [h₀] at ho
  exact ⟨z,H,L,g,t,c,s,ho,hl⟩

theorem Pair.delay (h : Pair P Q H L) (hi : i < 2)
    (hv : AtIndex (focus 3 2 12 P) (G*focus 3 2 18 Q) 12 128 i v) : v = 0 := by
  apply h.base.after_split h.tie h.cut h.split hv (by omega)
  intro t m hm ho
  rw [← GD.unit_order (h.split.col_ne h.tie.bp)] at ho
  have ht : t ≠ 0 := by
    intro e
    rw [e,h.orbit.order_zero] at ho
    omega
  rw [h.orbit.order ht] at ho
  have he := (Opposite.masses_mem L).mpr ⟨t^2,(GD.root_mem h.orbit.ne).mpr (by omega),ho⟩
  rw [h.mass,List.mem_singleton] at he
  rw [he]
  exact .inr ⟨by decide,1,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem delay (h : Chart P Q 2 3 10 3 6) (hi : i ≤ 13) (hq : i ≤ q+11)
    (hv : Value P (y K^q*Q) 12 256 i v) : v = 0 := by
  obtain ⟨z,H,L,g⟩ := pair h
  by_contra hn
  rw [← pow_one Q] at hv
  obtain ⟨j,W,hj,hw⟩ := hv.child_after_shift hn (by decide) g.tie.ap g.tie.bp z
    g.tie.first g.tie.second (l := 2*(i-11)) (by change 2*(i-11) ≤ 2*q; omega) (M := 128) (by omega)
  rw [pow_one] at hw
  exact hn (g.delay (by omega : j < 2) hw)

end J2.TwinTriples
