module

public import J2.Triple38.Tests
public import J2.Path.GroupOrbit
public import J2.Cover.Full

/-! # Exclusion of the two triple points of type 3 to 8 -/

@[expose] public section
noncomputable section
namespace J2.Triple38
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

theorem Pair.impossible (h : Pair P Q R f J z) : False := by
  obtain ⟨U,V,path,g,t|⟨A,B,s⟩⟩ := resolve (h.toFace.chart h.root (by decide))
  · have v := h.quiet (q := 1) (n := 23) (by decide : 0 < 2)
      (by decide) (by decide +kernel) (by decide) (by decide)
    have hv := h.read (by decide) path v 1
    rw [pow_one V] at hv
    obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
    rw [h.root] at hG
    have ht := t.endForm g path h.first h.second (h.centered z) hG (d := 3) rfl (by decide) rfl
    obtain ⟨T,hd,h₀,hdiv⟩ := hv.weighted_power_leading (p := 2) (m := 3*3)
      (by decide) t.ap t.bp t.first t.second (y_lead K 23 8 1) rfl (by decide) ht.da
    exact GD.linear_residue (q := 4) (d := 1) (w := 1) (p := 1) (j := 2) (e := 2)
      ht.da ht.db ht.first ht.second ht.eqn (by norm_num [h.jn]) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) rfl hd (by simpa only [pow_one] using hdiv)
      (h₀.trans (zero_mul _))
  obtain ⟨_,_,_,c⟩ := s.child
  have v := h.quiet (q := 2) (n := 12) (by decide : 0 < 5)
    (by decide) (by decide +kernel) (by decide) (by decide)
  exact c.impossible (s.step (by decide : 0 < 5) 2)
    (fun i hi w => h.read (by decide) path (fun j hj => v j (hj.trans hi)) w)

theorem exclude (g : Branch P Q H z 45 3 8 36 9 9 2 9 7 3) : False := by
  obtain ⟨⟨x,hx⟩,hl,hc⟩ := g.group_orbit (l := 1) (by decide) (by decide) (by decide +kernel)
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 11) rfl rfl
  exact Pair.impossible ⟨h,hx,hl,hc⟩

end J2.Triple38
