module

public import J2.NineBranches.Seven
public import J2.RatioMoment.Translation
public import J2.Cover.Orbit
public import J2.PowerTrace.Budget

/-! # The first weighted quotient at the sevenfold child of a double cover -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J v : K} {f L : K[X]} {i j w : ℕ}
open scoped Classical

structure Child (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 3 4 12 4 9 P Q f J where
  root : f.rootMultiplicity z = 7

namespace Child

variable (h : Child P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem mon : (border P).Monic := by rw [h.first]; exact h.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
theorem deg : (border P).natDegree = 27 := by rw [h.first,natDegree_pow,h.degree]

omit [CharZero K] [IsAlgClosed K] in
theorem order : (border P).rootMultiplicity z = 21 := by
  rw [h.first,order_pow h.monic.ne_zero,h.root]

omit [CharZero K] in
private theorem prior (prev : ∀ j < i, Quiet P Q 256 j) :
    RatioMoment.Before ((center z P)^1) (center z Q) 21 256 i := by
  rw [pow_one]
  exact RatioMoment.before prev (by decide) h.mon h.deg (by decide) (by decide) h.order

theorem quiet (hi : i ≤ 15)
    (ht : ∀ j ≤ i, ∀ d, d+14 ≤ j → AtIndex P (y K^d*Q) 27 256 j 0) :
    Quiet P Q 256 i := by
  have hc : (group f 7).card ≤ 1 := by
    have ht := group_bound f 7
    rw [h.degree] at ht
    omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev : ∀ j < i, Quiet P Q 256 j :=
      fun j hj => ih j hj (by omega) (fun m hm => ht m (by omega))
    refine RatioMoment.separate_group (w := i-13) (by decide) (by omega)
      h.first h.monic h.deg hc ?_ (fun d hd => ht i le_rfl d (by omega))
    intro t ht' d v hw hv
    by_cases he : t = z
    · subst t
      have hd := hw h.root
      rw [h.root] at hv
      obtain ⟨U,V,path,_,tie⟩ := (h.chart h.root (by decide)).forced
        (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
      have hh := (h.prior prev).move (by decide) path (G := y K^d) (v := v)
        (by rwa [pow_one])
      exact delayed tie (p := 1) (q := 1) (N := 256) (i := i) (by decide) hd
        (by omega) (by omega) (by rwa [pow_one V])
    have hl := Cover.two_orders h.monic.ne_zero he
    rw [h.root,h.degree] at hl
    have hs := (h.source.power 1).centered t
    rw [pow_one,mul_one] at hs
    exact light hs (by omega) (l := 6) (by decide) (by omega) (by omega) (by omega) hv

theorem impossible (ht : ∀ j ≤ 15, ∀ d, d+14 ≤ j → AtIndex P (y K^d*Q) 27 256 j 0) :
    False := by
  have hv := (h.quiet le_rfl ht).at_order h.mon h.order (by decide) 1
  have hx := h.prior (i := 15) (fun j hj => h.quiet (by omega) (fun m hm => ht m (by omega)))
  obtain ⟨U,V,path,h',t⟩ := (h.chart h.root (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
  have hw := hx.move (by decide) path (G := y K^1) (v := 0) (by rwa [pow_one (center z P)])
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  obtain ⟨T,hT,hv',hdiv⟩ := hw.weighted_power_leading (by decide) t.ap t.bp t.first t.second
    (y_lead K 5 3 1) rfl (by decide) hf.da
  exact NineBranches.seven_pole hf (by simp [h.jn]) hT (hv'.trans (zero_mul _))
    (by simpa using hdiv)

end Child

end J2.DoubleNine
