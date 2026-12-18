module

public import J2.Wide378.Thirty.Reverse
public import J2.Check.Local
public import J2.DoubleRim.Root

/-! # Two simultaneous width bounds from the reverse face -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R : Plane K} {f : K[X]} {a b d z J : K}
    {m n E F : ℕ}

structure Window (P Q : Plane K) (f : K[X]) (d : K) : Prop where
  first : border P = f^2
  leftRim : Rim 36 P d
  rightRim : Rim 54 Q d

variable [CharZero K] [IsAlgClosed K]

theorem Reverse.guide (h : Reverse P Q R f a J) : Guides P 36 Q 54 54 := by
  have g := h.full
  have hf := pow_ne_zero 2 g.monic.ne_zero
  have hu : Tall P 36 2 (f^2) := by
    refine ⟨by decide,by decide,layer_border g.first hf _,not_full_of_order hf (z := a) ?_ ?_,?_⟩
    · rw [order_pow g.monic.ne_zero,h.root]; decide
    · rw [order_pow g.monic.ne_zero,h.root,natDegree_pow,g.degree]; decide
    rw [natDegree_pow,g.degree]; decide
  exact (hu.outer (layer_border g.second (pow_ne_zero _ g.monic.ne_zero) 54)
    g.jn (i := 88) (by decide) g.equation).1

theorem Reverse.rims (h : Reverse P Q R f a J) :
    ∃ b d : K, Rim 36 (tilt b P) d ∧ Rim 54 (tilt b Q) d := by
  rcases h.alternatives with ⟨b,hb⟩|⟨b,c,hn,hb,hc⟩
  · have hv := h.orders.vertex
    have ht := top_of_mem h.high hv (by simp [wt_idx])
    have hy : PureRow (dir 1 1) P 72 b := full_multiplicity (ht.faceCol_ne (by decide))
      (h.high.faceCol_degree hv (by decide) (by decide)) hb
    obtain ⟨hu,hm⟩ := hy.translate h.high (n := 1) (by decide) (by decide)
    have g := h.shift b
    have hp := g.orders.half rfl hu hm
    have hq : tilt b Q ≠ 0 := fun e => (h.full.monic.pow 3).ne_zero
      (by rw [← g.full.second,e,map_zero])
    have hv' := g.guide.double (E := 36) (F := 54) (by decide)
      g.orders.vertex hq (p := 2) (by decide) le_rfl hp
    exact ⟨b,0,rim_same hp,rim_same hv'⟩
  have hp := h.half_width hb
  have hp' := h.half_width hc
  have side (t : K) := (h.shift t).guide.right (by decide) (by decide)
    (h.shift t).orders.vertex (by decide)
  exact ⟨b,c-b,rim_distinct hn hp hp',rim_distinct hn
    (side b hp (h.shift b).full.table.monic.bound)
    (side c hp' (h.shift c).full.table.monic.bound)⟩

theorem Frame.window (h : Frame P Q f a J) :
    ∃ b d : K, Window (tilt b P) (tilt b Q) f d := by
  obtain ⟨R,g⟩ := h.reverse
  obtain ⟨b,d,hp,hq⟩ := g.rims
  exact ⟨b,d,(g.shift b).full.first,hp,hq⟩

end J2.Wide378.Thirty
