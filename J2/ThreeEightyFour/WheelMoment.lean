module

public import J2.ThreeEightyFour.WheelSplit
import J2.Residue.FirstIndex
import J2.Residue.ReadZoom
import J2.Cover.Recover
import J2.Local.Terminal

/-! # Extracting the vanishing eighth moment at a single outer triple -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

theorem simple (h : Chart P Q 3 4 12 20 1) (hv : Value P (G*Q) 3 512 16 v) : v = 0 := by
  by_contra hn
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he,_⟩ := h.terminal (by decide +kernel)
  have hh := u.critical_eq he c.bound (by decide)
  obtain ⟨rfl,rfl⟩ := reduced_unique u.ap u.coprime (by decide : Nat.Coprime 32 3) (by omega)
  obtain ⟨W,_,hw⟩ := path.weighted hv (by decide)
  have ht : x K^128 ∣ zoom 32 3 (W*V) := by
    rw [map_mul,zoom_eq (m := 128) t.second]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := hw.zoom_min hn (by decide) t.ap t.bp t.first ht (by decide)
  exact (by decide : ¬ 128 ≤ 3*16+32*(3-1)) this

omit [IsAlgClosed K] in
theorem Inner.one (h : Inner P Q H L)
    (hz : 0 < (GD.unitLeading (col H)).rootMultiplicity z) :
    (GD.unitLeading (col H)).rootMultiplicity z = 1 := by
  have hn : z ≠ 0 := fun e => by rw [e,h.orbit.order_zero] at hz;omega
  rw [h.orbit.order hn] at hz ⊢
  have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hz,rfl⟩
  simpa [h.masses] using hm

theorem Inner.vanish (h : Inner P Q H L) (hv : Value P (y K*Q) 18 512 8 v) : v = 0 := by
  classical
  have ht : AtIndex (focus 1 3 18 P) (y K*focus 1 3 24 Q) 18 512 16 v := by
    refine hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.first (n := 25) ?_
      (by decide) (by decide)
    rw [map_mul,zoom_eq (m := 24) h.tie.second,show 25 = 1+24 by decide,pow_add,
      show zoom 1 3 (y K) = x K^1*y K by simp [zoom]]
    exact mul_mul_mul_comm _ _ _ _
  obtain ⟨hm,hd,⟨a,ha,hp⟩,_⟩ := h.split.normalized h.tie
  obtain ⟨g,hs,hw⟩ := ht.root_sum (r := 3) (m := 6) hp ha hm hd
    (by decide) (by decide) (by decide)
  have hg : ∀ z ∈ (GD.unitLeading (col H)).roots.toFinset, g z = 0 := by
    intro z hz
    have hn := (GD.root_mem hm.ne_zero).mp hz
    have ho := h.one hn
    have hc := h.chart.child h.tie h.cut h.split z
      (show (col H).rootMultiplicity z = 1 by rwa [GD.unit_order (h.split.col_ne h.tie.bp)] at ho)
      (by decide)
    have hh := hw z ((rootMultiplicity_pos hm.ne_zero).mp hn)
    rw [ho,map_mul] at hh
    exact simple hc hh
  rw [Finset.sum_eq_zero hg] at hs
  exact hs.symm

theorem Stage.recover (h : Stage P Q f L J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 3) :
    Value (center z P) (center z (y K*Q)) 9 512 8 0 := by
  have gy : Grid (y K) 5 4 (-5) := by
    intro m hm
    rw [y,MvPolynomial.support_X,Finset.mem_singleton] at hm
    simp [hm]
  refine h.moment.recover (u := 3) (v := 4) (E := 2) (F := 3) (a := 3) h.first h.monic
    h.degree (by decide) (by decide) (by decide)
    (h.gridP.character (by decide) (by decide) (by decide))
    ((gy.mul h.gridQ).character (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) hz ho (by decide) ?_ ?_
  · intro t ht
    have hn : t ≠ 0 := fun he => pow_ne_zero 4 hz (by rw [← ht,he,zero_pow (by decide : 4 ≠ 0)])
    rw [h.orbit.order hn,ht,← h.orbit.order hz,ho]
  intro t ht he w hv
  obtain ⟨u,_,_,hs⟩ := h.orbit.one_class h.masses
  have : t = 0 := by
    by_contra hn
    exact he ((hs t hn ht).trans (hs z hz (by omega)).symm)
  subst t
  rw [h.orbit.order_zero] at hv
  simp only [center,map_zero,add_zero,subst_id] at hv
  obtain ⟨H,T,hh⟩ := h.inner.2
  exact hh.vanish hv

end J2.ThreeEightyFour.Wheel
