module

public import J2.ThreeNinetyEight.Table
public import J2.RatioMoment.Multiple
public import J2.PowerTrace.Budget
import J2.Path.RowSite
import J2.Path.SingleOrbit
import J2.GD.LinearResidue

/-! # The two horizontal quadruple points of mass fifteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.PairedFour
open Polynomial Residue Poles MomentOrder RatioMoment PairColumns Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

set_option maxHeartbeats 650000 in
theorem tests (g : Branch P Q H z 36 3 11 15 6 3 1 3 2 4)
    (hp : Top (axis 1) P 18) :
    ∃ (U V : Plane K) (J : K),
      Face 3 11 3 2 6 U V (GD.unitLeading (col H)) J ∧
      Series (P^3) (Q^1) (U^3) (V^1) 54 3 1 9 ∧
      LocalTests (U^3) (V^1) 54 200 27 33 8 := by
  obtain ⟨U,V,J,h,hs⟩ := RatioMoment.series g hp (by decide : 0 < 3*(3*6))
    (p := 1) (e := 9) rfl
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 1) (by decide) (by decide +kernel)
  let f := GD.unitLeading (col H)
  have hc : (group f 4).card ≤ 1 := by
    have hi := group_bound f 4
    rw [show f.natDegree = 6 from h.degree] at hi
    omega
  have hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4 := by
    intro t
    by_cases ht : t = z^3
    · exact Or.inr (ht ▸ hz : f.rootMultiplicity t = 4)
    exact Or.inl (hl _ ht)
  refine ⟨U,V,J,h,hs,by rw [map_pow,h.first]; exact (h.monic.pow _).pow _,
    by rw [map_pow,h.first,natDegree_pow,natDegree_pow,h.degree],?_⟩
  intro j hj _
  have hb : budget 3 11 3 6 4 3 1 8 11 1 8 200 = true := by decide +kernel
  obtain ⟨w,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
  obtain ⟨hw,h₁,h₂⟩ := of_decide_eq_true hh
  have hv : border (U^3) = f^(3*3) := by rw [map_pow,h.first,← pow_mul]
  refine sparse_ratio hv h.monic.ne_zero (by decide : 0 < 3*3)
    ((h.source.power 1).denominator (by decide : 0 < 3)) hc hm hw (by omega) (by decide)
    (by omega) ?_
  intro t hn d v hwd hy
  have u := h.chart hn (by decide)
  obtain ⟨_,_,path,_,t'⟩ := u.forced (by decide +kernel) (by decide : Nat.Coprime 8 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial u (by decide)
  rw [map_pow,map_pow] at hy
  exact delayed t' (by decide : 0 < 3*(3*4)) hwd h₁ h₂ hy

end J2.ThreeNinetyEight.PairedFour

namespace J2.ThreeNinetyEight
open Polynomial Residue Poles PairedFour
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

open Sieve PairColumns MomentOrder RatioMoment

set_option maxHeartbeats 750000 in
theorem track1 (g : Routed P Q H z 3 11 30 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩) : False := by
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,h,hs,hw⟩ := tests g.toBranch (hT.minimal.horizontal hT.left)
  have hv : Quiet (U^3) (V^1) 200 8 := by
    apply RatioMoment.all_places hT (by decide) (hT.order_zero g.centered)
      (by decide) (by decide) (by decide) (D := 3) rfl (L := 33) rfl hs hw (by decide)
    intro t _ ht
    have ht' : rowSites (afterNine 396 398) 3 11 30 6 15 =
        [(⟨15,6,3,1,3,2,4⟩, ⟨15,3,[]⟩)] := by
      rw [to398]; decide +kernel
    obtain ⟨L,a,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
      hT.row_site g.centered (by decide) ht (lo := 396) (hi := 398) (by decide) (by decide)
    rw [ht',List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
    rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨R,S,_,_,hs',hw'⟩ := tests q.toBranch ((hT.translate t).minimal.horizontal (hT.translate t).left)
    exact ⟨he.symm,_,_,by rw [map_pow,map_pow]; exact hs',hw'⟩
  obtain ⟨hz,_⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  have ho : (border (U^3)).rootMultiplicity (z^3) = 3*(3*4) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero,hz]
  have ht := hv.at_order hw.monic ho (by decide) 2
  rw [map_pow,map_pow] at ht
  have hy := h.chart hz (by decide)
  obtain ⟨A,B,path,w,u⟩ := hy.forced (by decide +kernel) (by decide : Nat.Coprime 8 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hy (by decide)
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero (z^3)
  rw [hz] at hG
  have t := u.endForm w path h.first h.second (h.centered _) hG
    (d := 1) rfl (by decide) (by decide)
  obtain ⟨R,hd,h₀,hdiv⟩ := ht.weighted_power_leading
    (by decide) u.ap u.bp u.first (u.second.inward_power 1)
    (y_lead K 8 11 2) rfl (by decide) t.da
  rw [u.second.initial_power] at hdiv
  rw [zero_mul] at h₀
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 2)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

end J2.ThreeNinetyEight
