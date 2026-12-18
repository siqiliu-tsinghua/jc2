module

public import J2.Seven360.Fourth.Width
public import J2.Residue.DeepSharp
public import J2.Poles.Factors

/-! # Both half-mass poles are sharp at the first surviving moment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open Moment MomentOrder

theorem ordinary (h : Value (center z P) (center z (y K*Q)) 24 700 314 v)
    (g : Value (center z P) (center z Q) 24 700 314 0) (hs : Source P Q 48 360 (-2)) :
    v = 0 := by
  have hx := h.add (g.pad (-z) 0)
  rw [mul_zero,add_zero,pow_zero,one_mul,show center z (y K*Q)+MvPolynomial.C (-z)*center z Q =
    y K^1*center z Q by rw [center,map_mul,subst_y,map_neg];ring] at hx
  obtain ⟨B,R,hr,hb,rfl⟩ := hx
  obtain ⟨D,S,hS,hD,_⟩ := g
  have hu := ratio_of_source (hs.centered z)
  refine MomentOrder.centered hr hb (by decide) hu (by decide) (by decide) (by decide) ?_
  intro p hp
  rw [show p = 0 by omega,pow_zero,one_mul]
  exact ⟨S,replace_factor hS hr (hD.trans hb.symm),fun t ht => by
    by_contra hn
    have hh := Ratio.weight hS (by decide) hD (by omega : t+2*48 < 700) hn
      hu (by decide)
    omega⟩

def Tangent (P : Plane K) (z a : K) :=
  Bound (inward 2 1) (subst (x K) (shiftY 1 a) (center z P)) (-48)

theorem tangent (h : Value (center z P) (center z Q) 24 700 314 v)
    (hn : v ≠ 0) (hs : Source P Q 48 360 (-2)) : ∃ a : K, Tangent P z a := by
  apply h.raise hn (by decide) (hs.centered z).single (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide)
  obtain ⟨B,R,hr,hb,he⟩ := h
  exact hr.sharp (by decide) hb (by decide : 314+2*48 < 700) (he.trans_ne hn)
    (hs.centered z) (by decide) (by decide) (by decide)

theorem poles (hp : MonicY P 48) (hs : Source P Q 48 360 (-2))
    (hz : (border P).rootMultiplicity z = 24)
    (g : Piece P Q P T 48 700) (h : Piece P (y K*Q) P R 48 700)
    (hg : entry T 314 47 = 0) (hr : entry R 314 47 ≠ 0) :
    ∃ u v a b : K, u ≠ v ∧ border P = (X-C u)^24*(X-C v)^24 ∧
      Tangent P u a ∧ Tangent P v b := by
  obtain ⟨u,k,B,D,hk,_,ho,hu,hB,hD⟩ := h.pole (by decide) (by decide) hr
  have hl := hu.power_weight hk hB (by decide : 314+2*48 < 700) hD
    ((hs.multiple _).centered u) (by omega)
  have h₀ := hp.border_degree
  have he : k = 24 := by
    by_cases h' : u = z
    · rwa [h',hz,eq_comm] at ho
    have := Cover.two_orders hp.border_ne h'
    omega
  cases he
  have hn : ¬Value (center u P) (center u Q) 24 700 314 0 :=
    fun hv => hD (ordinary ⟨B,D,hu,hB,rfl⟩ hv hs)
  have hv : ∃ v : K, u ≠ v ∧ (border P).rootMultiplicity v = 24 := by
    by_contra! hh
    apply hn
    rw [← hg]
    refine g.select ho (by decide) (by decide) (by decide) hs ?_
    intro t ht _
    have := Cover.two_orders hp.border_ne ht
    have hlt := hh t ht.symm
    omega
  obtain ⟨v,hne,hv⟩ := hv
  have hf := pair_roots hp.border_monic h₀ ho hv hne
  have hw : AtIndex P Q 48 700 314 0 := ⟨P,T,g,hg⟩
  obtain ⟨p,q,ht,hv',hē⟩ := hw.split (by decide : 0 < 24) (by decide : 0 < 24) (by decide)
    one_ne_zero hne (by rw [map_one,one_mul,hf])
  have hp' : p ≠ 0 := fun e => hn (e ▸ ht)
  have hq' : q ≠ 0 := by intro e;rw [e,add_zero] at hē;exact hp' hē.symm
  obtain ⟨a,ha⟩ := tangent ht hp' hs
  obtain ⟨b,hb⟩ := tangent hv' hq' hs
  exact ⟨u,v,a,b,hne,hf,ha,hb⟩

end Fourth

end J2.Seven360
