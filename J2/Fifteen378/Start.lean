module

public import J2.Cover.Full
public import J2.Path.Witness
public import J2.Poles.NestedSplit
public import J2.Cluster.Unique
public import J2.Residue.Descend
public import J2.Poles.Outer
public import J2.Local.Outward

/-! # Two possible splits above the fifteenfold position -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f l₀ : K[X]}
    {J z : K} {i j d e : ℕ}

structure Base (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 2 3 42 6 21 P Q f J where
  mark : f.rootMultiplicity 0 = 15

theorem Base.shift (h : Base P Q f J) (hi : 0 < i) (z : K) :
    Base (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f J := by
  refine ⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    ?_,?_,h.jn,?_⟩,h.mark⟩
  · rw [border_shear P hi,h.first]
  · rw [border_shear Q hi,h.second]
  rw [localJac_subst_y,h.equation]
  simp [shiftY,x,y]

theorem Base.chart_zero (h : Base P Q f J) : Chart P Q 2 3 42 6 15 :=
  h.at_zero h.mark (by decide)

theorem Base.vertex (h : Base P Q f J) : idx 0 42 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  rw [← border_coeff,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff]
  exact one_ne_zero

def shifted (z t : K) (P : Plane K) :=
  subst (x K) (shiftY 2 t) (subst (x K) (shiftY 1 z) P)

theorem Base.shifted (h : Base P Q f J) (z t : K) :
    Base (Fifteen378.shifted z t P) (Fifteen378.shifted z t Q) f J :=
  (h.shift (by decide : 0 < 1) z).shift (by decide : 0 < 2) t

theorem near_eq (z t : K) (P : Plane K) : OneForty.near 0 z t P = shifted z t P := by
  simp only [shifted,OneForty.near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,
    subst_C,map_zero]
  congr 2
  ring

def label (w : Choice) : Prop :=
  w.a = 2 ∧ w.b = 1 ∧ w.d = 12 ∧ w.e = 4 ∧
    (w.zero = 5 ∨ 5 ∈ w.orders) ∧ (w.zero = 5 ∨ w.zero ≤ 2) ∧
    (w.orders.all fun k => decide (k = 5 ∨ k ≤ 2)) = true

def triple (w : Choice) : Prop :=
  w.a = 8 ∧ w.b = 3 ∧ w.d = 6 ∧ w.e = 10 ∧ w.zero = 0 ∧ w.orders = [1,1,1,1,1]

theorem options (w : Choice) (hw : w ∈ live 2 3 42 6 15 0 1 15) : label w ∨ triple w := by
  have hh : live 2 3 42 6 15 0 1 15 = [
      ⟨2,1,12,4,5,[5,2,2,1]⟩,⟨2,1,12,4,5,[5,5]⟩,⟨2,1,12,4,2,[5,5,2,1]⟩,
      ⟨2,1,12,4,1,[5,5,2,2]⟩,⟨2,1,12,4,0,[5,5,2,2,1]⟩,
      ⟨2,1,12,4,0,[5,5,5]⟩,⟨8,3,6,10,0,[1,1,1,1,1]⟩] := by decide +kernel
  simp only [hh,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold label triple <;> decide

structure Branching (P Q H : Plane K) (l : K[X]) (i j d e : ℕ) : Prop where
  tie : Tie P Q 2 3 15 i j
  cut : Cut 2 3 42 6 15 i j d e
  split : Split P Q H 2 3 15 i j
  proper : ∀ z : K, (col H).rootMultiplicity z ≠ 15
  orbits : Orbits (GD.unitLeading (col H)) l j ((col H).rootMultiplicity 0)
  picked : label ⟨i,j,d,e,(col H).rootMultiplicity 0,Opposite.masses l⟩ ∨
    triple ⟨i,j,d,e,(col H).rootMultiplicity 0,Opposite.masses l⟩

theorem Branching.cases (h : Branching P Q H l₀ i j d e) :
    (i = 2 ∧ j = 1 ∧ d = 12 ∧ e = 4) ∨ (i = 8 ∧ j = 3 ∧ d = 6 ∧ e = 10) := by
  rcases h.picked with ⟨hi,hj,hd,he,_⟩|⟨hi,hj,hd,he,_⟩
  · exact .inl ⟨hi,hj,hd,he⟩
  exact .inr ⟨hi,hj,hd,he⟩

variable [CharZero K] [IsAlgClosed K]

theorem Base.resolve (h : Base P Q f J) :
    ∃ a b H l i j d e, Branching (Fifteen378.shifted a b P) (Fifteen378.shifted a b Q) H l i j d e := by
  obtain ⟨U,V,i,j,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.chart_zero.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  have ht := options _ hL
  have hl : i ≤ 3*j := by
    rcases ht with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩ <;> dsimp only at h₁ h₂ <;> omega
  obtain ⟨a,b,h₁,h₂⟩ := Sixfold.quadratic path t hl
  rw [near_eq] at h₁ h₂
  subst U V
  exact ⟨a,b,H,L,i,j,d,e,t,u,s,hm,ho,ht⟩

omit [IsAlgClosed K] in
theorem start (h : Branch P Q H z 126 2 3 105 21 7 1 42 6 15) :
    ∃ (P Q : Plane K) (f : K[X]) (J : K), Base P Q f J ∧ Level (dir 1 8) P 42 := by
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  have ht := g.translate (z^7)
  refine ⟨_,_,_,_,⟨ht.toFace,?_⟩,ht.table.first⟩
  rw [order_comp g.monic.ne_zero (by
    rw [derivative_add,derivative_X,derivative_C,add_zero,eval_one]; exact one_ne_zero),
    eval_add,eval_X,eval_C,zero_add,
    GD.unit_order h.col_ne,h.col_order]

end J2.Fifteen378
