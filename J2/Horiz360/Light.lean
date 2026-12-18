module

public import J2.Path.RowSite
public import J2.ThreeSixty.Table

/-! # The four additional sites on a row containing the order 44 -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Sieve Opposite

theorem light (h : Horizontal P Q T r 5 60 12) (hc : Centered P Q r 5 60 12 44)
    (hr : r = 3 ∨ r = 4) (t : K) (ht : t ≠ 0) : 2*(row T).rootMultiplicity t < 12 := by
  obtain ⟨_,_,M,B,u,v,D,c,k,path,g,he,hm⟩ :=
    h.routed (t := 0) (by rw [h.order_zero hc]; decide)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hx : track r 5 60 12 M B u v D c k path (masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hm,?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true]
    intro hn
    simp only [Track.nine,track,Nat.add_sub_cancel] at hn
    exact nine_excludes g.centered.toNormal hn
  have ha : (afterNine 360 360).all (fun w => decide
      (w.candidate.shape.r = r → w.candidate.shape.s = 5 → w.height = 12 → w.route.endpoint = 44 →
       w.horizontal = [44,4,4,4,4])) = true := by
    rw [to360]
    rcases hr with rfl|rfl <;> decide +kernel
  have hv : masses (row T) = [44,4,4,4,4] :=
    of_decide_eq_true (List.all_eq_true.mp ha _ hx) rfl rfl rfl (he.trans (h.order_zero hc))
  by_cases hn : (row T).rootMultiplicity t = 0
  · rw [hn]; decide
  have hu : (row T).rootMultiplicity t ∈ masses (row T) := (masses_mem (row T)).mpr
    ⟨t,(GD.root_mem h.ne).mpr (Nat.pos_of_ne_zero hn),rfl⟩
  have hh := Cover.two_orders h.ne ht
  rw [h.order_zero hc,h.degree] at hh
  simp [hv] at hu
  omega

end J2.Horiz360
