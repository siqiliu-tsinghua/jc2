module

public import J2.Path.Crossing
public import J2.Cover.Orbit
public import J2.Poles.Translate
public import J2.Moment.Unit
public import J2.Poles.PrincipalBound
public import J2.OneSixtyEight.Det

/-! # The sevenfold point and its five light neighbours -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyEight.Seven
open Residue Moment

variable {K : Type*} [Field K] {P Q H R Z : Plane K} {f : Polynomial K} {z J : K}

structure Data (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Data 2 3 4 3 12 5 P Q R f J where
  root : f.rootMultiplicity 0 = 7
  small : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

open Polynomial in
theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 56 2 3 44 12 4 1 4 3 7) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Data U V R f J := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 44 12 4 1 4 3 7).corners 2 3 = [(0,[7,1,1,1,1])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have hn := pow_ne_zero 4 h.root_ne
  have hh := h.column_positions ho
  have ht := hh.order hn
  rw [pow_one,hz] at ht
  have hl (t : K) (h' : t ≠ z^4) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 := by
    by_cases he : t = 0
    · subst t
      have := (Cover.positive_zero h).2
      omega
    have ht' := Cover.two_orders g.monic.ne_zero h'
    rw [g.degree,ht] at ht'
    rw [hh.order he,pow_one] at ht' ⊢
    by_contra! hn'
    have hm := (Opposite.masses_mem L).mpr
      ⟨t,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hn'),rfl⟩
    rw [hc.2] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  refine ⟨_,_,_,_,_,g.translate (z^4),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,ht]
  · intro t h'
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C];simp),eval_add,eval_X,eval_C]
    exact hl _ (by simpa using h')

namespace Data

theorem reverse (h : Data P Q R f J) :
    Source (invert 5 24 P) (invert 5 36 Q) 112 168 2 :=
  h.table.source h.source (by decide) (by decide) (by decide)

theorem monicQ (h : Data P Q R f J) : MonicY Q 36 :=
  ⟨h.table.second.axis_of_level (by decide),
    Double.monic_slice (m := 12) (n := 3) (γ := 5) h.table.second h.second h.monic h.degree⟩

variable [CharZero K] [IsAlgClosed K]

theorem tie (h : Data P Q R f J) : Tie P Q 2 3 7 1 2 := by
  have ht := h.at_zero h.root (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

end Data

open MvPolynomial

structure Quotient (P Q Z : Plane K) (d : ℕ := 19) : Prop where
  box : Box Z 7 d
  wt : Bound (inward 1 2) Z (-14)
  relation : x K^8 ∣ y K^7*Q-P*Z

variable [CharZero K] [IsAlgClosed K]

theorem quotient_of {n : ℕ} {W : Polynomial K}
    (h : Poles.Principal 2 3 4 3 12 7 n P Q f W J)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) (ht : Tie P Q 2 3 7 1 2) :
    ∃ Z, Quotient P Q Z ∧ entry Z 4 6 = W.coeff 4 := by
  obtain ⟨B,u,m⟩ := model h.poly.height h.poly.origin 100
  have hP : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet B (along u*(y K^7*Q)) 24 8 := by
    apply m.quiet (r := 28) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 2)
      ht.first h₁ (h.source.multiple _)
    · intro i hi t hne hv
      rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
      have := hs _ hne
      rw [show f.rootMultiplicity t = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hZy,hZx,hZ⟩ := m.clear (by decide) (by decide)
    ((bound_y_pow _ _).mul h.secondHeight) ha
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← hP,row_order_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
  have hw := Moment.bound ht.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hZx hZ
  exact ⟨Z,⟨⟨hZx,hZy⟩,hw,hZ⟩,
    m.compare (k := 6) h.poly (by decide) (by decide) ha hZ (by decide)⟩

theorem Data.quotient (h : Data P Q R f J) :
    ∃ Z, Quotient P Q Z ∧ entry Z 4 6 = entry R 4 23 := by
  have hh : Poles.Principal 2 3 4 3 12 7 0 P Q f (slice R 23) J :=
    ⟨h.monic,h.degree,h.root,h.clock,h.first,h.second,h.jn,h.equation,h.bound,
      by decide,h.table.poly,by rw [h.table.monic.top]; simp,h.monicQ.bound⟩
  rw [← slice_coeff]
  exact quotient_of hh h.small h.tie

end J2.OneSixtyEight.Seven
