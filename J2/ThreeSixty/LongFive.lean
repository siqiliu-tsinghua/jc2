module

public import J2.ThreeSixty.Control
public import J2.TwinFives.Long
public import J2.RatioMoment.Translation

/-! # Transporting the local moment test through a linear shift at a tenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open TwinFives MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

private theorem longFive (h : Face 2 3 20 4 20 P Q f J)
    (hw : RatioMoment.Control P Q 40 40 60) (hz : f.rootMultiplicity z = 10)
    (hl : ∀ x, x ≠ z → f.rootMultiplicity x ≤ 4) (hn : Cluster.Parent P 2 20 2) : False := by
  obtain ⟨u,_,g⟩ := pair (h.chart hz (by decide)) (centered_parent hn hw.monic.ne_zero z)
    (by decide +kernel) (a := 3) (by decide +kernel) (by decide)
  have ho : (border P).rootMultiplicity z = 20 := by rw [h.first,order_pow h.monic.ne_zero,hz]
  have move {i p : ℕ} {v : K} (hprev : ∀ j < i, Quiet P Q 384 j)
      (hv : Value (center z P) (y K^p*center z Q) 20 384 i v) :
      Value (subst (x K) (shiftY 1 u) (center z P))
        (y K^p * subst (x K) (shiftY 1 u) (center z Q)) 20 384 i v := by
    have hh := RatioMoment.before hprev hw.pos hw.monic hw.degree (by decide) (by decide) ho
    have ht := hh.congr (H := shiftY 1 (-u)^p) hv (by simp [shiftY])
    simpa [shiftY] using ht.shift (by decide) (by decide : 0 < 1) u
  have hm (x : K) : f.rootMultiplicity x ≤ 4 ∨ f.rootMultiplicity x = 10 := by
    by_cases hx : x = z
    · exact .inr (hx ▸ hz)
    exact .inl (hl x hx)
  have hc : (group f 10).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have hi := (mem_group (by decide : 0 < 10)).mp ha
    have hj := (mem_group (by decide : 0 < 10)).mp hb
    have he (x : K) (hx : f.rootMultiplicity x = 10) : x = z := by
      by_contra ht
      have := hl _ ht
      omega
    exact (he _ hi).trans (he _ hj).symm
  have quiet (i : ℕ) (hi : i ≤ 25) : Quiet P Q 384 i := by
    refine hw.quiet (by omega) ?_
    intro j hj hprev
    have hh {p : ℕ} {v : K} (hp : 2*j ≤ 44+3*p)
        (hv : Value (center z P) (y K^p*center z Q) 20 384 j v) : v = 0 := by
      refine g.prior (move hprev hv) (d := 2*j-44) ?_ (by omega) (by omega)
      rw [map_pow,show zoom 3 2 (y K) = x K^3*y K from subst_y _ _,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    by_cases hlast : j = 25
    · subst j
      refine sparse_target (ratio_of_source h.source) (by decide) hw.monic hw.degree ho
        (by decide) ?_ (by decide) (by decide) hprev (d := 2) (by decide)
        (fun p v hp => hh (by omega))
      intro x hx
      have := hl x hx
      rw [h.first,order_pow h.monic.ne_zero]
      omega
    refine sparse_heavy h.first h.monic.ne_zero (by decide) h.source.single hc hm
      (w := j-22) (by omega) (by omega) (by decide) (by omega) ?_
    intro x hx p v hp hv
    obtain rfl : x = z := by_contradiction fun hn => by have := hl x hn; omega
    exact hh (by omega) hv
  have hv (i : ℕ) (hi : i ≤ 25) (p : ℕ) :=
    move (i := i) (fun j hj => quiet j (by omega))
      ((quiet i hi).at_order hw.monic ho (by decide) p)
  apply g.test (by decide)
  intro j hj hj'
  interval_cases j
  · exact ⟨1,24,by decide,rfl,by decide,hv _ (by decide) _⟩
  · exact ⟨0,23,by decide,rfl,by decide,hv _ (by decide) _⟩
  · exact ⟨1,25,by decide,rfl,by decide,hv _ (by decide) _⟩

theorem tenTwenty (g : Routed P Q H z 2 3 100 20 80 20 5 1 20 4 10 ⟨80,5,[]⟩) : False := by
  obtain ⟨U,V,J,w,_,_,hw⟩ := controlled g.toBranch g.centered
    (by decide) (by decide) rfl (e := 25) rfl
  obtain ⟨hx,h₁⟩ := g.toBranch.single_orbit (l := 5) (by decide) (by decide +kernel)
  apply longFive w hw hx
  · obtain ⟨_,hclock⟩ := w.clock
    intro a ha
    have := hclock.no_resonance a
    have := h₁ a ha
    omega
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hi : ((Sieve.Edge.mk 80 20 5 1 20 4 10).corners 2 3).all
      (fun t => decide (2 ∈ t.2)) = true := by decide +kernel
  have hm := of_decide_eq_true (List.all_eq_true.mp hi _ (g.corners ho hz))
  obtain ⟨y,_,hy⟩ := Cluster.realize g.col_ne (g.column_positions ho) hm
  intro d e _ hd
  have hh := hd y
  rw [w.first,order_pow w.monic.ne_zero,GD.unit_order g.col_ne,hy] at hh
  exact cancel_step (by decide : 0 < 2) hh

end J2.ThreeSixty
