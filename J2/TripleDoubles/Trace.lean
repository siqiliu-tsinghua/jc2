module

public import J2.PowerTrace.Pair
public import J2.PowerTrace.Budget
public import J2.PowerTrace.Split
public import J2.Cover.Recover
public import J2.Cover.Representatives
public import J2.Residue.ConjugatePair

/-! # Isolating the twelfth-order point with the quotient Q²/P³ -/

@[expose] public section
noncomputable section
namespace J2.TripleDoubles
open Polynomial Residue Poles Cluster MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {f g L : K[X]} {J z a b x y v : K}

abbrev Input (P Q R : Plane K) (f : K[X]) (J : K) :=
  FullClass 3 5 9 2 18 4 12 4 P Q R f J

theorem read (h : Input P Q R f J) :
    Value (P^3) (Q^2) 108 200 10 0 := by
  obtain ⟨_,u,hr,hc⟩ := reverse_ratio h.table (by decide) (by decide) h.source
    (by decide) (E' := 189) rfl (F' := 315) rfl (by decide) (p := 3) (by decide) 2
  have hv := reverse_test u (by decide) (by decide) hr (E := 81) rfl (F := 90) rfl hc
    (natDegree_one (R := K)) monic_one (i := 10) (N := 200) (by decide) (by omega)
  rw [map_one,one_mul] at hv
  obtain ⟨B,W,hp,he⟩ := hv
  have hB : border B = f^9 := by
    have hb := hp.border_of_degree (by decide) (h.monic.pow 9)
      (by rw [natDegree_pow,h.degree]) one_ne_zero
      (by rw [map_pow,h.first,← pow_mul,map_one,one_mul])
    exact hb
  have ho (t : K) : (border B).rootMultiplicity t = 9*f.rootMultiplicity t := by
    rw [hB,order_pow h.monic.ne_zero]
  have hw := hp.select_rational ((ho 0).trans (by rw [h.root]) :
    (border B).rootMultiplicity 0 = 108) (by decide) (by decide)
    (i := 10) (by decide) ((h.source.power 2).denominator (by decide : 0 < 3)) (by
      intro t ht _
      have hu := Cover.two_orders h.monic.ne_zero ht
      rw [h.root,h.degree] at hu
      have h₄ := (h.masses t).resolve_right (by omega)
      rw [ho]
      omega)
  rw [he] at hw
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw

structure Pair (P Q : Plane K) (f L : K[X]) (J : K) : Prop extends Face 3 5 3 4 12 P Q f J where
  orbits : Orbits f L 3 0
  orders : Opposite.masses L = [2,2]
  small : Cover.Character 1 3 0 P
  large : Cover.Character 1 3 0 Q
  zero : AtIndex (P^3) (Q^2) 108 100 4 0

theorem child (h : Input P Q R f J) : ∃ U V : Plane K, ∃ g L J, Pair U V g L J := by
  have g := h.chart h.root (by decide)
  simp only [center,map_zero,add_zero,subst_id] at g
  have hl : live 3 5 9 2 9 0 1 12 = [⟨2,3,3,4,0,[2,2]⟩] := by decide +kernel
  obtain ⟨H,L,t,u,s,_,ho,hm⟩ := unique_split g (by intro _ _ h _; exact h)
    (by decide +kernel) hl (by decide)
  obtain ⟨α,β,J',ha,_,hf⟩ := g.split_coordinates t u s
  have hv := (read h).next_ratio (by decide) t.ap t.bp t.first t.second
    (j := 4) (M := 100) (by decide) (by decide)
  exact ⟨_,_,_,_,_,hf,ho,hm,
    (t.first.focus_character t.bp (by decide) (by decide)).scale α,
    (t.second.focus_character t.bp (by decide) (by decide)).scale β,hv.scale_ratio ha β⟩

end J2.TripleDoubles
