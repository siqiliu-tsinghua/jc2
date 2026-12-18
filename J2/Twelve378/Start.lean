module

public import J2.Cover.Full
public import J2.Path.Witness
public import J2.Poles.NestedSplit
public import J2.Cluster.Unique
public import J2.OneFifty.Endgame

/-! # A triple root restricts the first split of the twelvefold root -/

@[expose] public section
noncomputable section
namespace J2.Twelve378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] {P Q H U V R : Plane K} {f g L : K[X]}
    {a b z t u v J α β : K} {i j k l e m n N : ℕ}

structure Base (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 2 3 42 6 21 P Q f J where
  mark : f.rootMultiplicity 0 = 12
  triple : ∃ t, f.rootMultiplicity t = 3

theorem Base.shift (h : Base P Q f J) (hi : 0 < i) (z : K) :
    Base (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f J := by
  refine ⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    ?_,?_,h.jn,?_⟩,h.mark,h.triple⟩
  · rw [border_shear P hi,h.first]
  · rw [border_shear Q hi,h.second]
  rw [localJac_subst_y,h.equation]
  simp [shiftY,x,y]

theorem Base.vertex (h : Base P Q f J) : idx 0 42 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  have hd : (f^2).natDegree = 42 := by rw [natDegree_pow,h.degree]
  rw [← border_coeff,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff]
  exact one_ne_zero

theorem Base.light (h : Base P Q f J) (hz : z ≠ 0) : f.rootMultiplicity z ≤ 6 := by
  obtain ⟨t,ht⟩ := h.triple
  by_cases hn : z = t
  · rw [hn,ht]
    decide
  have h₀ : t ≠ 0 := by rintro rfl; rw [h.mark] at ht; contradiction
  have hh := three_orders h.monic.ne_zero hn hz h₀
  rw [ht,h.mark,h.degree] at hh
  omega

structure Opening (P Q U V H : Plane K) (L : K[X]) (i j e k : ℕ) : Prop where
  path : Shifts 2 3 6 12 P Q U V
  chart : Chart U V 2 3 42 6 12
  tie : Tie U V 2 3 12 i j
  cut : Cut 2 3 42 6 12 i j 6 e
  split : Split U V H 2 3 12 i j
  orbits : Orbits (GD.unitLeading (col H)) L j k
  mass : Opposite.masses L = [1]
  options : (i = 10 ∧ j = 3 ∧ e = 8 ∧ k = 9) ∨ (i = 38 ∧ j = 11 ∧ e = 28 ∧ k = 1)

theorem choices : live 2 3 42 6 3 0 1 12 = [⟨10,3,6,8,9,[1]⟩,⟨38,11,6,28,1,[1]⟩] := by
  decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem Base.resolve (h : Base P Q f J) : ∃ U V H L i j e k, Opening P Q U V H L i j e k := by
  obtain ⟨t,ht⟩ := h.triple
  have hp : Parent P 2 42 3 := by
    intro d e _ hd
    have hh := hd t
    rw [h.first,order_pow h.monic.ne_zero,ht] at hh
    exact cancel_step (by decide : 0 < 2) hh
  obtain ⟨U,V,i,j,d,e,path,g,w,c,he|⟨hlt,H,s,hm⟩⟩ := (h.at_zero h.mark (by decide)).resolve
  · exact absurd (g.gridEnd w c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) w c hlt s hm
  rw [choices,List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;> rw [h₀] at ho
  · exact ⟨U,V,H,L,10,3,8,9,path,g,w,c,s,ho,hl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨U,V,H,L,38,11,28,1,path,g,w,c,s,ho,hl,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem input (h : Branch P Q H z 126 2 3 105 21 7 1 42 6 12) :
    ∃ U V f J, Base (K := K) U V f J ∧ Level (dir 1 8) U 42 := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 105 21 7 1 42 6 12).corners 2 3 = [(0,[12,3])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨t,_,ht⟩ := (Opposite.masses_mem (a := 3) L).mp (by simp [hc.2])
  have hh := h.column_positions ho
  have tn : t ≠ 0 := by
    intro he
    rw [he,rootMultiplicity_eq_zero hh.nz] at ht
    omega
  have hn := pow_ne_zero 7 h.root_ne
  have hg := g.translate (z^7)
  refine ⟨_,_,_,_,⟨hg.toFace,?_,t-z^7,?_⟩,hg.table.first⟩
  all_goals rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  · rw [zero_add,hh.order hn,pow_one,hz]
  rw [sub_add_cancel,hh.order tn,pow_one,ht]

end J2.Twelve378
