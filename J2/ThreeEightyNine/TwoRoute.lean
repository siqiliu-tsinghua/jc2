module

public import J2.ThreeEightyNine.TwoDepth
public import J2.Transfer.RouteOrders
public import J2.Cluster.LiftLayer
import J2.Orbit363.Return
import J2.Approx.Power

/-! # Divisibility at the second central slope -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

abbrev central (P : Plane K) := Cluster.focus 1 1 30 (left2 P)

namespace Twin

theorem central_region (g : Twin P Q R T f J A 3) : Region (left2 P) 30 := by
  have h := g.centered (z:=0) (by decide : 0 < 30) (by have := g.origin; omega)
  simpa [center] using h

theorem central_orders (g : Twin P Q R T f J A 3) (z : K) :
    6 ∣ (border (central P)).rootMultiplicity z := by
  have hu : Bound (inward (↑(1:ℕ)) 1) (left2 P) (-((↑(1:ℕ):ℤ)*↑(30:ℕ))) :=
    g.central_region.large
  rw [Nat.cast_one] at hu
  rw [central,Cluster.focus,Nat.cast_one,hu.border_reindex]
  exact g.central_region.orders (by decide : 0 < 1) (by decide : 0 < 1)
    (by decide) hu z

theorem central_degree (g : Twin P Q R T f J A 3) : (border (central P)).natDegree = 30 := by
  have hu : Bound (inward (↑(1:ℕ)) 1) (left2 P) (-((↑(1:ℕ):ℤ)*↑(30:ℕ))) :=
    g.central_region.large
  rw [Nat.cast_one] at hu
  rw [central,Cluster.focus,Nat.cast_one,hu.border_reindex]
  exact g.central_region.start.front_degree (by decide : 0 < 1) (by decide : 0 < 1)

theorem second_orders (g : Twin P Q R T f J A 3)
    (hk : 0 < k) (hs : Starts (center z (central P)) k)
    (hi : 0 < i) (hj : 0 < j) (hl : i*k < j*24)
    (hw : Bound (inward i j) (center z (central P)) (-((i:ℤ)*k))) (w : K) :
    6 ∣ (col (front (center z (central P)) k i j)).rootMultiplicity w := by
  have h : Bound (dir (↑(2:ℕ)) 1) P 66 := g.split.level
  have hm : (border (left2 P)).rootMultiplicity 0 = 30 := by have := g.origin; omega
  unfold left2 at hm
  rw [h.border_reindex] at hm
  have ht : Top (dir (↑(2:ℕ)) 1) P 66 :=
    top_of_mem h g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨hu,e⟩ := Orbit363.shift_focus (k:=1) (m:=30) g.central_region.large z 0
  rw [show subst (x K) (shiftY 0 z) = center z by simp [shiftY,center]] at e
  change Cluster.focus 1 1 30 (subst (x K) (shiftY 1 z) (left2 P)) = center z (central P) at e
  rw [← e] at hs hw ⊢
  let U := subst (x K) (shiftY 1 z) (left2 P)
  let a : J2.Arc K := ⟨2,1,1,shiftY 1 z,0,by decide,by decide,by decide,
    by simp [shiftY],by simp [shiftY,y]⟩
  let b : J2.Arc K := ⟨2,(i:ℤ)+j*1,j,shiftY 1 z,0,by decide,by positivity,by omega,
    by simp [shiftY],by simp [shiftY,y]⟩
  have hf := J2.Arc.focus (v:=a) (E:=6) ht (by change 2*6 < (66:ℤ); decide)
    (by decide : 0 < 30) hm hu (by change 0 < (24:ℤ); decide)
  change a.Focus P 6 66 24 (col (front U 30 1 1)) at hf
  have ho : (col (front U 30 1 1)).rootMultiplicity 0 = k := by
    rw [Nat.cast_one] at hu
    rw [row_order_zero,← hs.ord,Cluster.focus,Nat.cast_one,hu.border_reindex]
    rfl
  let H := col (front (Cluster.focus 1 1 30 U) k i j)
  have hd : H.natDegree = k := hs.front_degree hi hj
  have hr : J2.Arc.Route P 6 66 b (j*24-i*(k:ℤ)) H := by
    refine (J2.Arc.Route.first hf).step rfl rfl ?_ ?_ ?_ (hk.trans_eq hd.symm)
      (hd.trans ho.symm) ?_
    · change 0 < 1*((i:ℤ)+j*1)-1*j
      simpa using hi
    · exact Cluster.lift_layer hu hs 54 hj hw
    · rw [sub_pos]; exact_mod_cast hl
    · rw [hd]; dsimp only [a,b]; ring
  have hh := hr.both g.tall (layer_border g.second (g.monic.pow 3).ne_zero 9)
    g.jn (by decide : ((13:ℕ):ℤ) = 6+9-2) g.equation (by decide) (by decide) w
  change 6 ∣ H.rootMultiplicity w
  omega

end Twin

end J2.ThreeEightyNine.Eights
