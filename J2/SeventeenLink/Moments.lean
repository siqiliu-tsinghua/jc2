module

public import J2.SeventeenLink.Move
public import J2.Seventeen.Physical
public import J2.Residue.Select

/-! # Transferring three missing moments below the light poles -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k : ℕ}

structure Pair (U V P Q : Plane K) : Prop where
  left : Level (dir 1 2) U 48
  right : Level (dir 1 2) V 72
  nonzero : border U ≠ 0
  degree : (border U).natDegree = 48
  order : (border U).rootMultiplicity 0 = 42
  source : Source U V 96 144 4
  first : zoom 2 1 U = x K^(2*42)*P
  second : zoom 2 1 V = x K^(2*63)*Q

namespace Pair
variable (h : Pair U V P Q)
include h

theorem outer (hv : (j+72)*2 < k+47*2) (hk : k ≤ 60) :
    Value U (y K^j*V) 42 400 k 0 := by
  have hb : Level (dir 1 2) (y K^j*V) (j+72) := by
    exact (((bound_y _ _).pow _).mul h.right).mono (by rw [Nat.cast_add,add_mul])
  obtain ⟨B,R,hw,he⟩ := above_level h.left hb h.nonzero h.degree (by decide)
    (by decide : 0 < 2) (N := 400) hv
  have hz := (hw.full_order (by decide) h.nonzero h.degree 0).trans h.order
  have ht := hw.select_power hz (by decide) (by decide) (i := k) (by omega)
    (h.source.multiple (y K^j)) (by
      intro z hn _
      have hd := Cover.two_orders hw.monic.border_ne hn
      rw [hw.monic.border_degree,hz] at hd
      refine ⟨by omega,?_⟩
      have hh := mul_le_mul_of_nonneg_right (by omega : (96:ℤ)+k-144 ≤ 12)
        (Int.natCast_nonneg ((border B).rootMultiplicity z))
      norm_num
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using ht

/-- The fourth moment only reaches row 60, below the first possible
contribution from the six roots outside the chosen group. -/
theorem inner (hi : 6 < i) (hi' : i ≤ 8) (hj : j ≤ 4) :
    AtIndex P (y K^j*Q) 42 100 i 0 := by
  have hv := h.outer (k := i+2*(j+22)) (j := j) (by omega) (by omega)
  obtain ⟨hu,hp⟩ := read_at h.first
  obtain ⟨hw,hq⟩ := read_at (product h.second j)
  have ht := hv.next (by decide) (by decide : 0 < 2) (by decide : 0 < 1)
    hu hw (j := i) (M := 100) (by omega) (by omega)
  rwa [hp,hq] at ht

theorem impossible (g : Seventeen.Marked 21 P Q f J) : False := by
  obtain ⟨B,R,hr,hb⟩ := prepared (by rw [g.first]; exact g.monic.pow _)
    (show (border P).natDegree = 42 by rw [g.first,natDegree_pow,g.degree])
    (by decide) (by decide : 0 < 100) Q
  obtain ⟨M,t⟩ := g.values hr hb
  obtain ⟨G,S,T,a⟩ := g.site
  have vanish (i j : ℕ) (hi : 6 < i) (hi' : i ≤ 8) (hj : j ≤ 4) : M i j = 0 := by
    obtain ⟨B,R,hw,he⟩ := h.inner hi hi' hj
    have ht : border B = border P :=
      hw.border_of_degree (by decide) (by rw [g.first]; exact g.monic.pow _)
        (by rw [g.first,natDegree_pow,g.degree]) (one_ne_zero (α := K)) (by simp)
    exact ((t i hi' j).unique (g.value hw ht hi') (by omega)).trans he
  exact g.exclude_zero a t (vanish 7 2 (by decide) (by decide) (by decide))
    (vanish 7 1 (by decide) (by decide) (by decide)) (vanish 8 4 (by decide) (by decide) (by decide))

end Pair

end J2.SeventeenLink
