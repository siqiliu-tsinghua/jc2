module

public import J2.FourHundred.SevenOrbit
public import J2.RatioMoment.Reverse
public import J2.RatioMoment.Ramified
public import J2.Residue.Select
import J2.Residue.Passage
import J2.Residue.Single
import J2.Poles.Angle

/-! # Carrying two switched moments through the intermediate side of slope four -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SevenPair
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

structure Window (P Q U V : Plane K) (f : K[X]) : Prop where
  outer : ∃ g J, Face 3 4 25 3 25 P Q g J ∧ g.rootMultiplicity 0 = 15 ∧
    ∀ x, x ≠ 0 → g.rootMultiplicity x ≤ 5
  inner : ∃ J, Face 3 4 5 3 15 U V f J
  orders : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 7
  link : RatioMoment.Ramified 3 2 60 90 Q (P^2) V (U^2)

namespace Window

variable (h : Window P Q U V f)
include h

theorem select (hi : i ≤ 53) (hv : AtIndex Q (y K^j*P^2) 100 512 i v) :
    Value Q (y K^j*P^2) 60 512 i v := by
  obtain ⟨g,J,hg,hz,ho⟩ := h.outer
  obtain ⟨B,R,hb,rfl⟩ := hv
  have he (w : K) : (border B).rootMultiplicity w = 4*g.rootMultiplicity w := by
    rw [hb.full_order (by decide) (by rw [hg.second]; exact pow_ne_zero _ hg.monic.ne_zero)
      (by rw [hg.second,natDegree_pow,hg.degree]),hg.second,order_pow hg.monic.ne_zero]
  have hs : PowerSource Q (y K^j*P^2) 100 150 3 :=
    ⟨P,75,2,dvd_mul_left _ _,rfl,hg.source.swap⟩
  have hv := hb.select_power (z := 0) (k := 60) (i := i) (by rw [he,hz]) (by decide)
    (by decide) (by omega) hs (by
      intro w hw _
      have hl := ho w hw
      rw [he]
      constructor
      · omega
      push_cast
      nlinarith)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

theorem earlier (hj : j ≤ 1) (hi : i < 52+j) (hv : AtIndex Q (y K^j*P^2) 100 512 i v) :
    v = 0 := by
  have hx := h.select (by omega) hv
  by_cases hh : 2*i+3*(60-1) < 3*(j+90)
  · apply hx.early h.link.height h.link.ap h.link.bp h.link.left _ hh (by omega)
    apply (((bound_y _ _).pow j).mul h.link.right).mono
    change (j:ℤ)*(-(3:ℤ)) + _ ≤ _
    push_cast
    omega
  obtain ⟨γ,hγ,hu⟩ := h.link.descend hx (j := 2*i+3*(60-1)-3*(j+90))
    (M := 128) (by omega) (by omega)
  obtain ⟨J,g⟩ := h.inner
  exact (mul_eq_zero.mp (early g (by decide) h.orders (by omega) hu)).resolve_left hγ

theorem read (hT : Horizontal R W T 3 4 75 25) (hc : Centered R W 3 4 75 25 75)
    (ht : PairColumns.Series (W^1) (R^2) (Q^1) (P^2) (1*(4*25)) 4 1 54) :
    AtIndex V (y K^1*U^2) 60 128 10 0 := by
  have hr (j : ℕ) (hj : j ≤ 1) : NullResidue (W^1) (y K^j*R^2) (1*(4*25)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      refine RatioMoment.right_only hT (by decide) (hT.only_center hc (by decide))
        (hT.order_zero hc) (by decide) (by decide)
        (Below.of_monomials fun i hi => ih i hi (by omega))
        ht (by decide) (by omega : 52+j < 512) (by omega) ?_
      intro D S hw
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [slice_coeff]
      rw [pow_one,one_mul] at hw
      exact h.earlier hj hi ⟨D,S,hw,rfl⟩
  have hv := ht.read (hr 1 (by decide)) (by decide)
    (by rw [pow_one,one_mul]; exact hT.right_orders.1) (by decide : 53 < 512)
  rw [pow_one,one_mul] at hv
  obtain ⟨_,_,he⟩ := h.link.descend (h.select (by decide) hv) (j := 10) (M := 128)
    rfl (by decide)
  rwa [mul_zero] at he

end Window

end J2.FourHundred.SevenPair
