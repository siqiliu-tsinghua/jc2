module

public import J2.Six352.Child
public import J2.Poles.NestedSplit
public import J2.Poles.Translate
public import J2.Sixfold.Shift
public import J2.Path.Apply
public import J2.Cover.Full

/-! # The sextuple branch of type 3 to 11 -/

@[expose] public section
noncomputable section
namespace J2.Six352
open Polynomial Residue Poles MomentOrder Cluster RatioMoment
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {i w : ℕ}

private theorem parent (h : Data 3 11 8 3 8 5 P Q R f J)
    (hr : f.rootMultiplicity 0 = 6) (t : Tie P Q 3 11 6 1 2)
    {α β : K} (ha : α ≠ 0) (hc : β ≠ 0) :
    Parent (P^2) Q ((MvPolynomial.C α*focus 1 2 (3*6) P)^2)
      (MvPolynomial.C β*focus 1 2 (11*6) Q) := by
  have hu : border (P^2) = f^6 := by rw [map_pow,h.first,← pow_mul]
  refine ⟨?_,?_,by rw [hu,order_pow h.monic.ne_zero,hr],?_,
    ⟨t.bp,by decide,?_,?_,?_⟩⟩
  · have ht := of_table h.table (by decide) (by decide) h.source (by decide)
      (E' := 96) rfl (F' := 352) rfl (by decide) (by decide : 0 < 2) 1
    rwa [pow_one,mul_one] at ht
  · have ht := (h.source.power 1).denominator (by decide : 0 < 2)
    rwa [pow_one,mul_one] at ht
  · intro t ht
    have hl := Cover.two_orders h.monic.ne_zero ht
    rw [h.degree,hr] at hl
    rw [hu,order_pow h.monic.ne_zero]
    omega
  · simpa only [Nat.cast_one,one_mul] using t.first.inward_power 2
  · simpa only [Nat.cast_one,one_mul] using t.second
  exact ⟨α^2,β,pow_ne_zero 2 ha,hc,by
    rw [show 36 = 2*(3*6) by rfl,t.first.focus_power,mul_pow,map_pow],rfl⟩

theorem six (h : Data 3 11 8 3 8 5 P Q R f J) (hr : f.rootMultiplicity 0 = 6) : False := by
  have ch := h.at_zero hr (by decide)
  obtain ⟨U,V,a,b,d,e,path,ch',t,u,he|⟨hlt,H,g,hm⟩⟩ := ch.resolve
  · exact absurd (ch'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨T,ho,hT⟩ := Cluster.split ch' (n := 8) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 3 11 8 3 8 0 1 6 = [⟨1,2,10,5,4,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hT
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hT
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨α,β,J,hα,hβ,hf⟩ := ch.split_coordinates t u g
  refine Block.impossible ⟨hf,ho.order_zero.trans h₀,?_⟩ (parent h hr t hα hβ)
  intro x hx
  rw [ho.order hx]
  by_contra! hs
  have ht := (Opposite.masses_mem T).mpr ⟨_,(GD.root_mem ho.ne).mpr
    (by omega : 0 < T.rootMultiplicity (x^2)),rfl⟩
  rw [hl,List.mem_singleton] at ht
  omega

theorem exclude (g : Routed P Q H z 3 11 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 5) rfl rfl
  apply six (h.translate (z^4))
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C,derivative_X]; simp),
    eval_add,eval_X,eval_C,zero_add,GD.unit_order g.col_ne,g.col_order]

end J2.Six352
