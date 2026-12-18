module

public import J2.Small360.Halt

/-! # A divisibility obstruction for unequal stopping ratios -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}
variable [CharZero K] [IsAlgClosed K]

namespace Ray

omit [IsAlgClosed K] in
theorem Tracks.divides {t : Ray P E c f} (k : t.Tracks Q F B) (w : K) :
    E ∣ B*(t.p.rootMultiplicity w:ℤ) := by
  obtain ⟨G,g,k,hw,r⟩ := k
  have ho := r.orders t.pos (t.row.ne t.bp) (k.ne t.bp) t.degree w
  refine ⟨g.rootMultiplicity w,?_⟩
  apply mul_left_cancel₀ t.pos.ne'
  linear_combination -(t.p.rootMultiplicity w:ℤ)*hw - E*ho

theorem divides (h t : Ray P E c f) (hs : h.Final)
    (hlt : t.d*h.A < h.d*t.A) (w : K) : h.A ∣ h.d*(t.p.rootMultiplicity w:ℤ) := by
  obtain ⟨Q,F,B,D,⟨s⟩,he,all⟩ := hs
  have hw := all t hlt.le
  have ht : E*t.d < t.A*(E+B-D) := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    have hp := h.ep
    linear_combination E*hlt + t.A*he
  have hd := ((t.comparison s hw).2 ht).divides w
  have hb := dvd_sub (dvd_add (dvd_mul_right E (t.p.rootMultiplicity w:ℤ)) hd) (hw.divides w)
  rw [← add_mul,← sub_mul] at hb
  obtain ⟨m,hm⟩ := hb
  refine ⟨m,?_⟩
  apply mul_left_cancel₀ h.ep.ne'
  linear_combination (t.p.rootMultiplicity w:ℤ)*he + h.A*hm

end Ray

end J2.Small360
