module

public import J2.TwentyOne360.Child
public import J2.Cluster.Unique
public import J2.Residue.Descend
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # Excluding the twenty-onefold point for degrees 270 and 360 -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne360
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

theorem column (h : Data 3 4 18 2 27 4 P Q R f J) (hz : f.rootMultiplicity 0 = 21) : False := by
  have g := h.at_zero hz (by decide)
  obtain ⟨H,L,t,u,s,_,ho,hl⟩ := unique_split g g.parent_index (by decide +kernel)
    (show live 3 4 18 2 21 0 1 21 = [⟨2,3,12,4,0,[7]⟩] by decide +kernel) (by decide)
  obtain ⟨α,β,J,hα,hβ,hf⟩ := g.split_coordinates t u s
  obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 7 ∈ Opposite.masses L by simp [hl])
  have hh : Block (MvPolynomial.C α*focus 2 3 63 P) (MvPolynomial.C β*focus 2 3 84 Q)
      (GD.unitLeading (col H)) J x := by
    refine ⟨hf,(GD.unit_order (s.col_ne t.bp) _).trans hx,?_⟩
    intro y hy
    have hn : y ≠ 0 := by rintro rfl; rw [ho.order_zero] at hy; omega
    rw [ho.order hn] at hy ⊢
    have ht := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hy,rfl⟩
    rwa [hl,List.mem_singleton] at ht
  refine hh.impossible (U := P) (V := Q) ⟨?_,?_,?_,?_,t.ap,t.bp,by decide,t.first,t.second,
    α,β,hα,hβ,rfl,rfl⟩
  · have ht := of_table h.table (by decide) (by decide) h.source (by decide)
      (E' := 270) rfl (F' := 360) rfl (by decide) (by decide : 0 < 1) 1
    simpa using ht
  · have ht := (h.source.power 1).denominator (by decide : 0 < 1)
    simpa using ht
  · rw [h.first,order_pow h.monic.ne_zero,hz]
  intro y hy
  have hh := Cover.two_orders h.monic.ne_zero hy
  rw [h.degree,hz] at hh
  rw [h.first,order_pow h.monic.ne_zero]
  omega

theorem exclude (g : Branch P Q H z 90 3 4 63 27 3 1 18 2 21) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g (γ := 4) rfl rfl
  apply column (h.translate (z^3))
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C,derivative_X]; simp),
    eval_add,eval_X,eval_C,zero_add,GD.unit_order g.col_ne,g.col_order]

end J2.TwentyOne360
