module

public import J2.FourHundred.TripleChange
public import J2.ThreeEightyFour.Eighteen

/-! # The triple-root system at horizontal masses seventy-six and four -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Third
open Polynomial Residue Poles RatioMoment PairColumns GD.Triples

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical
open TripleSixteen (SimpleOrTriple)
open ThreeEightyFour.TripleColumn

/-- The two numerators come from the same corrected Keller pair. -/
structure Input (P Q R T U V : Plane K) (f : K[X]) (J : K) : Prop where
  top : Horizontal P Q T 3 4 80 20
  centered : Centered P Q 3 4 80 20 76
  pair : Keller P R
  site : Face 3 4 4 3 20 U V f J
  orders : SimpleOrTriple f
  first : Series (P^1) (R^1) U V 60 4 1 8
  second : Series (P^2) (R^2) (U^2) (V^2) 120 4 1 12

namespace Input
variable (h : Input P Q R T U V f J) {g A : K[X]} {a w : K → K}
include h

theorem tests (hj : j < 4) : Test U V 60 40 5 j := by
  refine ⟨vertical (X^j),0,by simp,fun _ => rfl,?_⟩
  refine first_test h.top h.pair (by decide) (h.top.only_center h.centered (by decide))
    (h.top.order_zero h.centered) (by decide) (by decide) (by decide) h.first
    (by rw [h.site.first]; exact h.site.monic.pow _) (by rw [h.site.first,natDegree_pow,h.site.degree])
    (by decide) (d := j) (by rw [natDegree_X_pow]) (by intro i hi;omega) ?_
  intro l _ i hi c hc
  exact TripleSixteen.early h.site h.orders (by decide) hi hc

theorem square (ht : ∀ z ∈ group f 3, Sample U V f z J (w z) (a z))
    (hd : g.natDegree ≤ 8) : AtIndex (U^2) (vertical g*V^2) 120 100 10 0 := by
  refine first_test h.top h.pair (by decide) (h.top.only_center h.centered (by decide))
    (h.top.order_zero h.centered) (by decide) (by decide) (by decide) h.second
    (by rw [map_pow,h.site.first]; exact (h.site.monic.pow _).pow _)
    (by rw [map_pow,h.site.first,natDegree_pow,natDegree_pow,h.site.degree])
    (by decide) hd (by intro i hi;omega) ?_
  intro l _ i hi c hc
  obtain ⟨b,hb,hl⟩ := group_sum h.site h.orders hi.le hc
  rw [← hb]
  exact Finset.sum_eq_zero fun z hz => (ht z hz).early hi (hl z hz)

theorem uniform (ht : ∀ z ∈ group f 3, Sample U V f z J (w z) (a z))
    (hm : InitialMoments (group f 3) w 4) (hd : A.natDegree ≤ 1)
    (he : ∀ z ∈ group f 3, A.eval z = w z*(derivative (nodes (group f 3))).eval z)
    (hc : (group f 3).card ≤ 6) (hz : z ∈ group f 3) :
    ∀ y ∈ group f 3, a y = a z := by
  refine common_value hc (linear_moments hm hd he) ?_
    (fun y hy => mul_ne_zero (nodes_simple hy) (pow_ne_zero _ (ht y hy).vn))
    (fun y hy => (ht y hy).law) hz
  intro j hj
  obtain ⟨b,hb,hl⟩ := group_sum h.site h.orders le_rfl (h.square ht
    (g := nodes (group f 3)*X^j) (by rw [natDegree_mul (nodes_monic _).ne_zero
      (monic_X_pow j).ne_zero,nodes_degree,natDegree_X_pow];omega))
  rw [← hb]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(ht y hy).tenth (by rw [eval_mul,vanishing_nodes hy,zero_mul]) (hl y hy)]
  rw [derivative_mul,eval_add,eval_mul,eval_mul,vanishing_nodes hy,eval_pow,eval_X]
  ring

end Input

end J2.FourHundred.Third

namespace J2.FourHundred
open Polynomial Residue Poles Third
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

open ThreeEightyFour.TripleColumn

theorem track31 (g : Routed P Q H z 3 4 80 20 76 20 4 1 4 3 3 ⟨76,4,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨U,V,R,J,d,hc,hK,h₁,h₂⟩ := Third.change g.toBranch h hz
  have hs := multiplicities g.toBranch
  have w₀ : Third.Input P Q R T U V (GD.unitLeading (col H)) J :=
    ⟨h,g.centered,hK,d,hs,h₁,h₂⟩
  obtain ⟨w,hm,hv⟩ := zero_moments d hs (fun _ => w₀.tests)
  obtain ⟨x,_,hx,_⟩ := Cover.orbit g.toBranch
  have hp := (mem_group (by decide : 0 < 3)).mpr (hx x rfl)
  obtain ⟨L,D,F,c,hn,hf,ht,r⟩ := locate d hs hm hv ⟨x,hp⟩ hz
  obtain ⟨a,hv'⟩ := samples d hc hv
  have hu := w₀.uniform hv' hm (by have := r.td;omega) ht (by omega) hp
  obtain ⟨α,hα,hd⟩ := r.common (P := U) (Q := V) (t := a x) hf ht ⟨x,hp⟩
    (fun y hy => by rw [← hu y hy];exact hv' y hy)
  obtain ⟨W,G,β,hw⟩ := r.normalize hα hd
  rcases hn with hn|hn
  · rw [hn] at hw
    exact hw.five
  rw [hn] at hw
  exact hw.six

end J2.FourHundred
