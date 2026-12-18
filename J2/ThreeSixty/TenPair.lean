module

public import J2.ThreeSixty.Control
public import J2.TwinFives.Short

/-! # Moment tests at two tenfold points on the double cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open TwinFives MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

private theorem twoFives (h : Face 2 3 10 3 30 P Q f J)
    (hw : RatioMoment.Control P Q 60 20 30) (hz : f.rootMultiplicity z = 10)
    (hm : ∀ x, f.rootMultiplicity x ≤ 3 ∨ f.rootMultiplicity x = 10)
    (hc : (group f 10).card ≤ 2) (hn : Cluster.Parent P 2 10 2) : False := by
  have hv (i : ℕ) (hi : i ≤ 13) (q : ℕ) :
      Value (center z P) (y K^q*center z Q) 20 384 i 0 := by
    have ho : (border P).rootMultiplicity z = 20 := by rw [h.first,order_pow h.monic.ne_zero,hz]
    apply Quiet.at_order _ hw.monic ho (by decide)
    refine hw.quiet (by omega) ?_
    intro j hj _
    refine sparse_heavy h.first h.monic.ne_zero (by decide) h.source.single hc hm
      (w := 2*(j-11)) (by omega) (by omega) (by decide) (by omega) ?_
    intro t ht d v hd hv'
    have g := short_pair (h.chart ht (by decide)) (centered_parent hn hw.monic.ne_zero t)
    refine g.prior hv' (d := 2*(j-11)) ?_ (by omega) (by omega)
    rw [map_pow,show zoom 1 2 (y K) = x K^1*y K from subst_y _ _,pow_one,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _
  have g := short_pair (h.chart hz (by decide)) (centered_parent hn hw.monic.ne_zero z)
  apply g.test (by decide)
  intro j hj hj'
  interval_cases j
  · exact ⟨1,12,by decide,rfl,by decide,hv _ (by decide) _⟩
  · exact ⟨0,12,by decide,rfl,by decide,hv _ (by decide) _⟩
  · exact ⟨1,13,by decide,rfl,by decide,hv _ (by decide) _⟩

theorem tenPair (g : Routed P Q H z 2 3 90 30 70 30 5 2 10 3 10 ⟨70,10,[]⟩) : False := by
  obtain ⟨U,V,J,w,_,_,hw⟩ := controlled g.toBranch g.centered
    (by decide) (by decide) rfl (e := 15) rfl
  obtain ⟨x,hx,h₁,h₂⟩ := g.toBranch.orbit_bound (l := 3) (by decide) (by decide +kernel)
  have h₀ := (Cover.positive_zero g.toBranch).1
  have he := h₂ 0 (by simpa using (pow_ne_zero 2 hx).symm)
  have hc := group_lt w.monic.ne_zero h₀ (k := 10) (by omega)
  rw [w.degree] at hc
  apply twoFives w hw (h₁ _ rfl) _ (by omega)
  · obtain ⟨L,_,ho,hz⟩ := g.positions
    have hi : ((Sieve.Edge.mk 70 30 5 2 10 3 10).corners 2 3).all
        (fun t => decide (2 ∈ t.2)) = true := by decide +kernel
    have hm := of_decide_eq_true (List.all_eq_true.mp hi _ (g.corners ho hz))
    obtain ⟨y,_,hy⟩ := Cluster.realize g.col_ne (g.column_positions ho) hm
    intro d e _ hd
    have hh := hd y
    rw [w.first,order_pow w.monic.ne_zero,GD.unit_order g.col_ne,hy] at hh
    exact cancel_step (by decide : 0 < 2) hh
  intro t
  by_cases ht : t^2 = x^2
  · exact .inr (h₁ t ht)
  exact .inl (h₂ t ht)

end J2.ThreeSixty
