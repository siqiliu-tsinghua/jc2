module

public import J2.FourSevens.Fan
public import J2.Minors.Reflect
public import J2.Minors.Leading
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Poles.PrincipalBound

/-! # The first surviving row on the fortyfold column -/

@[expose] public section
noncomputable section
namespace J2.FourSevens
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G R H : Plane K} {z w v J : K} {f g L : K[X]} {i j q : ℕ}

open scoped Classical

open Minors Hankel Opposite

structure Model (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 8 1 40 3 P Q R f J where
  order : f.rootMultiplicity 0 = 28
  parent : Parent P 2 8 4
  light : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 4

theorem input (h : Branch P Q H z 112 2 3 72 40 2 1 8 1 28) :
    ∃ (U V R : Plane K) (f : K[X]) (J : K), Model U V R f J := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 72 40 2 1 8 1 28).corners 2 3 =
    [(0,[28,4,4])] by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have hd : L.natDegree = 36 := by rw [← masses_total,hc.2]; decide
  have ht : (GD.unitLeading (col H)).rootMultiplicity 0 = 4 := by rw [hh.order_zero,hd]
  have hn := pow_ne_zero 2 h.root_ne
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 3) rfl rfl
  refine ⟨_,_,_,_,_,g.translate (z^2),?_,parent_of_order (by decide) g.monic.ne_zero
    g.first (w := 0) (by rw [ht]) _,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,
      hh.order hn,pow_one,hz]
  intro t ht'
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  rcases eq_or_ne (t+z^2) 0 with he|he
  · rw [he,ht]
  rw [hh.order he,pow_one]
  by_contra! hl
  have hm := (masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr
    (show 0 < L.rootMultiplicity (t+z^2) by omega),rfl⟩
  rw [hc.2] at hm
  have h₂ := Cover.two_orders hh.ne (show t+z^2 ≠ z^2 by simpa)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

namespace Model
variable (h : Model P Q R f J)
include h

theorem selected (hr : Read P (y K^j*Q) P 80 100 g) (hi : i ≤ 9) :
    Value P (y K^j*Q) 56 100 i (g.coeff i) := by
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  have hh := ht.select_local (z := 0) (i := i) (k := 56)
    (by rw [h.first,order_pow h.monic.ne_zero,h.order])
    (by omega) (by omega) (by omega)
  suffices Value (center 0 P) (center 0 (y K^j*Q)) 56 100 i (entry T i (80-1)) by
    simpa [center] using this
  apply hh
  intro z l v hz hl he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  have := h.light z hz
  rw [map_mul] at hv
  exact MomentOrder.light (h.source.centered z).single (l := 8) (by omega)
    (by decide) (by omega) hl (by omega) hv

theorem initial (hr : Read P (y K^j*Q) P 80 100 g) (hj : j ≤ 6) :
    At 9 g (g.coeff 9) ∧ (3 < j → g.coeff 9 = 0) ∧ (j = 3 → g.coeff 9 ≠ 0) := by
  have hc := h.toFace.at_zero h.order (by decide)
  have hv := leading hc h.parent le_rfl hj (h.selected hr le_rfl)
  refine ⟨?_,fun ht => hv.1 (by omega),fun ht => hv.2 ht rfl⟩
  have hd : X^9 ∣ g := X_pow_dvd_iff.mpr fun i hi =>
    (leading hc h.parent hi.le hj (h.selected hr hi.le)).1 (by omega)
  obtain ⟨p,rfl⟩ := hd
  exact ⟨p,rfl,by rw [coeff_X_pow_mul',ite_eq_left (by omega),tsub_self,coeff_zero_eq_eval_zero]⟩

end Model

end J2.FourSevens
