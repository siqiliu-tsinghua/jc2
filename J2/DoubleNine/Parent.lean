module

public import J2.DoubleNine.Child
public import J2.Cover.Input

/-! # Using two independent centered tests at both heavy roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J v : K} {f L : K[X]} {i j w : ℕ}
open scoped Classical

open RatioMoment

structure First (P Q U V : Plane K) (f : K[X]) (J z : K) : Prop where
  step : Step 1 27 36 P Q U V
  child : Child U V f J z

namespace First

variable (h : First P Q U V f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem earlier {d : ℕ} (prev : ∀ k < i, ∀ q, Value P (y K^q*Q) 27 512 k 0)
    (hj : j ≤ 15) (hd : d+14 ≤ j) (hi : j+d+10 < i) :
    AtIndex U (y K^d*V) 27 256 j 0 := by
  obtain ⟨a,_,hh⟩ := h.step.descend (prev (j+d+10) hi d) (j := j) (M := 256)
    (by omega) (by omega)
  rwa [mul_zero] at hh

theorem delay (hi : i ≤ 26) (hw : (i-22)/2 ≤ w)
    (prev : ∀ k < i, ∀ q, Value P (y K^q*Q) 27 512 k 0)
    (hv : Value P (y K^w*Q) 27 512 i v) : v = 0 := by
  by_cases he : i < w+10
  · apply hv.early (n := i+27) (by decide) (by decide : 0 < 1) h.step.pos
      (by simpa using h.step.left) _ (by omega) (by omega)
    have hb := ((bound_y K (inward 1 1)).pow w).mul h.step.right
    exact hb.mono (by simp; omega)
  let t := i-10-w
  have ht : t+w+10 = i := by unfold t; omega
  have hh := h.child.quiet (show t ≤ 15 by omega) (by
    intro j hj d hd
    exact h.earlier prev (by omega) hd (by omega))
  obtain ⟨a,ha,B,W,hW,he⟩ := h.step.descend hv (j := t) (M := 256) (by omega) (by omega)
  have hz := hh.entry (by decide : 0 < 27) (by omega) h.child.mon h.child.deg hW
  rw [slice_coeff,he] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem impossible (prev : ∀ k < 27, ∀ q, Value P (y K^q*Q) 27 512 k 0) : False :=
  h.child.impossible fun _ hj _ hd => h.earlier prev hj hd (by omega)

end First

def Integral (P Q : Plane K) := ∃ U V f J z, First P Q U V f J z

theorem not_all (h : Cover.Data 3 4 21 5 2 P Q f J)
    (hz : f.rootMultiplicity z = 9) (hl : ∀ t, f.rootMultiplicity t ≤ 4 ∨ f.rootMultiplicity t = 9)
    (hs : ∀ t, f.rootMultiplicity t = 9 → Integral (center t P) (center t Q)) : False := by
  have hx : Source P Q 63 84 5 := ⟨J,h.axis.equation⟩
  obtain ⟨R,tab⟩ := table h.first_monic (by decide) (by decide : 0 < 1)
    (Cover.diag h.first) (Cover.diag h.second)
  have hc : (group f 9).card ≤ 2 := by
    have hh := group_bound f 9
    rw [h.degree] at hh
    omega
  have ho (t : K) (ht : f.rootMultiplicity t = 9) :
      (border P).rootMultiplicity t = 27 := by rw [h.axis.first,order_pow h.monic.ne_zero,ht]
  have quiet_all (i : ℕ) (hi : i < 27) : Quiet P Q 512 i := by
    refine quiet_of tab (by decide) (by decide) hx (by decide)
      (E' := 0) (F' := 0) rfl rfl (by decide) (by omega) ?_
    intro j hj prev
    refine sparse_group (w := (j-22)/2) h.axis.first h.monic.ne_zero hc (by omega) ?_
    intro t ht w v hw hv
    rcases hl t with h₀|h₀
    · have ht := (hx.power 1).centered t
      rw [pow_one,mul_one] at ht
      exact light ht (by omega) (l := 12) (by decide) (by omega) (by omega) (by omega) hv
    obtain ⟨_,_,_,_,_,hh⟩ := hs t h₀
    rw [h₀] at hv
    exact hh.delay (by omega) (hw h₀)
      (fun m hm => (prev m hm).at_order tab.monic.border_monic (ho t h₀) (by decide)) hv
  obtain ⟨_,_,_,_,_,hh⟩ := hs z hz
  exact hh.impossible (fun m hm => (quiet_all m hm).at_order tab.monic.border_monic
    (ho z hz) (by decide))

end J2.DoubleNine
