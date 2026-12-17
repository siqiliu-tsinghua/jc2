module

public import J2.TwentyEightEnd.Input
public import J2.Cover.Grid
public import J2.Approx.DoubleWidth

/-! # The two orders twelve and their common zero residue at index 31 -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}

structure Frame (P Q : Plane K) (f : K[X]) (a b J : K) : Prop
    extends TwentyEightEnd.Data 7 2 5 P Q f b J where
  ne : a ≠ 0
  roots : ∀ t, t^2 = a^2 → f.rootMultiplicity t = 12
  axis : f.rootMultiplicity 0 = 4
  small : ∀ t, t^2 ≠ a^2 → f.rootMultiplicity t ≤ 4

theorem input (g : Routed P Q H z 2 3 84 28 84 28 7 2 28 5 12 ⟨84,28,[]⟩) :
    ∃ P Q : Plane K, ∃ f a b J, Frame P Q f a b J := by
  obtain ⟨P,Q,b,J,h⟩ := TwentyEightEnd.input g (.inr rfl) rfl (.inr rfl)
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit g.toBranch
  obtain ⟨L,κ,hc,he⟩ := g.toBranch.positions
  have hm := g.toBranch.corners hc he
  rw [show (Sieve.Edge.mk 84 28 7 2 28 5 12).corners 2 3 = [(0,[12])]
    by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hm
  have hx := g.toBranch.column_positions hc
  have ht := hx.total
  rw [h.face.degree,← hx.order_zero,← Opposite.masses_total,hm.2] at ht
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 4 := by
    simp at ht
    omega
  refine ⟨P,Q,_,a,b,J,h,ha,ho,hz,?_⟩
  intro t ht
  by_cases he : t = 0
  · rw [he,hz]
  have := hl _ he ht
  omega

namespace Frame

variable (h : Frame P Q f a b J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem monic : MonicY P 56 :=
  Approx.monic_level h.left.top (by decide) (by rw [h.face.first]; exact h.face.monic.pow _)
    (by rw [h.face.first,natDegree_pow,h.face.degree])

theorem vanish : Value (center a P) (center a Q) 24 160 31 0 := by
  obtain ⟨L,R,he,hr,_,hl⟩ := h.monic.divide_level (by decide) h.left.top h.right.top
    le_rfl (h.right.top.axis_of_level (by decide))
  have hw := whole h.monic hr (show P ∣ Q-R from ⟨L,by rw [he,add_sub_cancel_right]⟩) 160
  have hv : entry R 31 (2*28-1) = 0 := by
    by_contra hn
    have hh := hl _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right,dir_one] at hh
    norm_num at hh
  refine Cover.orbit_zero hw h.face.first h.face.monic h.face.degree
    ((rootMultiplicity_pos h.face.monic.ne_zero).mp (by rw [h.axis]; decide))
    (by decide) (h.left.grid.character (E := 56) (u := 1) (by decide) (by decide) (by decide))
    (h.right.grid.character (E := 84) (by decide) (by decide) (by decide))
    (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide) h.ne
    (h.roots _ rfl) h.roots ?_ hv
  intro t ht ht'
  have hs := h.small t ht'
  rintro v ⟨_,_,hr,hb,he⟩
  by_contra hn
  have := hr.power_weight (by omega) hb (by decide : 31+2*(2*28) < 160)
    (he.trans_ne hn) (h.face.source.single.centered t) (by omega)
  omega

end Frame

end J2.TwinTwelve
