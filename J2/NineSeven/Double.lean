module

public import J2.NineSeven.Group
public import J2.RatioMoment.Translation
public import J2.GD.LinearResidue

/-! # First nonzero weighted moment on the double cover of the ninefold point -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue Poles MomentOrder Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L : ℕ}

open scoped Classical


namespace Block

variable (h : Block 2 3 15 5 4 P Q f J)
include h

omit [CharZero K] in
private theorem prior (hz : f.rootMultiplicity z = 4)
    (prev : ∀ j < i, Quiet (P^3) Q 256 j) :
    RatioMoment.Before (center z P^3) (center z Q) 24 256 i := by
  have ho : (border (P^3)).rootMultiplicity z = 24 := by rw [h.power,order_pow h.monic.ne_zero,hz]
  rw [← map_pow]
  exact RatioMoment.before prev (by decide) h.monic_power h.size (by decide) (by decide) ho

private theorem step (hi : i ≤ 26) (hw : w ≤ 3) (ht : 7*i < 130+26*w)
    (prev : ∀ j < i, Quiet (P^3) Q 256 j)
    (tests : ∀ d < 2*w, AtIndex (P^3) (y K^d*Q) 54 256 i 0) : Quiet (P^3) Q 256 i := by
  have hc : (group f 4).card ≤ 2 := by
    have := group_bound f 4
    rw [h.degree] at this
    omega
  apply h.separate hc (by decide) (by omega) (by omega) _ tests
  intro z hz d v hd hv
  have ch := h.chart hz (by decide)
  obtain ⟨_,_,path,_,t⟩ := ch.forced (by decide +kernel) (by decide : Nat.Coprime 26 7) rfl
  have hu := (h.prior hz prev).move (by decide) path hv
  exact delayed t (p := 3) (q := 1) (N := 256) (i := i) (by decide) hd
    (by omega) (by omega) (by rwa [pow_one])

/-- The parent controls two more child indices per row. The first two
Taylor coefficients of each heavy root enter at 19 and 23 respectively. -/
theorem initial (ht : i ≤ 25) {q : ℕ} (hq : 19 ≤ i → 2 ≤ q) (hq' : 23 ≤ i → 4 ≤ q)
    (tests : ∀ j ≤ i, ∀ d < q, AtIndex (P^3) (y K^d*Q) 54 256 j 0) :
    Quiet (P^3) Q 256 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev (j : ℕ) (hj : j < i) : Quiet (P^3) Q 256 j :=
      ih j hj (by omega) (by omega) (by omega) (fun l hl => tests _ (by omega))
    by_cases hi : i < 19
    · exact h.step (w := 0) (by omega) (by decide) (by omega) prev (by intros; omega)
    by_cases hi' : i < 23
    · exact h.step (w := 1) (by omega) (by decide) (by omega) prev
        (fun _ hd => tests _ le_rfl _ (by omega))
    exact h.step (w := 2) (by omega) (by decide) (by omega) prev
      (fun _ hd => tests _ le_rfl _ (by omega))

theorem ramified : Child 2 20 256 (P^3) Q := by
  refine ⟨by decide,by decide,h.monic_power,h.size,?_⟩
  intro i hi q t hq ht tests
  exact h.initial (by omega) (by omega) (by omega) tests

/-- At index 26 one needs six tests. Test five has odd total weight
and comes from the missing congruence class in the quadratic cover. -/
theorem double (g : Parent 2 U V (P^3) Q) : False := by
  have tests (j : ℕ) (hj : j ≤ 26) (d : ℕ) (hd : d ≤ 5) :
      AtIndex (P^3) (y K^d*Q) 54 256 j 0 := by
    apply g.step.earlier g.control.monic g.root (i := 21) (N := 512)
      (fun k hk => g.quiet h.ramified (by decide) (by omega)) <;> omega
  have prev (j : ℕ) (hj : j < 26) : Quiet (P^3) Q 256 j :=
    h.initial (q := 4) (by omega) (by omega) (by omega)
      (fun l hl d hd => tests l (by omega) d (by omega))
  have hv := h.step (w := 3) (by decide : 26 ≤ 26) (by decide) (by decide)
    prev (fun d hd => tests _ le_rfl d (by omega))
  obtain ⟨x,hx⟩ := h.root
  have ho : (border (P^3)).rootMultiplicity x = 24 := by rw [h.power,order_pow h.monic.ne_zero,hx]
  have hu := hv.at_order h.monic_power ho (by decide) 2
  rw [map_pow] at hu
  have ch := h.chart hx (by decide)
  obtain ⟨_,_,path,ch',t⟩ := ch.forced (by decide +kernel) (by decide : Nat.Coprime 26 7) rfl
  have ht := (h.prior hx prev).move (by decide) path hu
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero x
  rw [hx] at hG
  have u := t.endForm ch' path h.first h.second (h.centered x) hG (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,h₀,hdiv⟩ := ht.weighted_power_leading (p := 3) (m := 2*4)
    (by decide) t.ap t.bp t.first t.second (y_lead K 26 7 2) rfl (by decide) u.da
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 1)
    u.da u.db u.first u.second u.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd (by simpa only [pow_one] using hdiv)
    (h₀.trans (zero_mul _))

end Block

end J2.NineSeven
