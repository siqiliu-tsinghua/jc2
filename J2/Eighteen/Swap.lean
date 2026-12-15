module

public import J2.Eighteen.Reverse
public import J2.Eighteen.Quarter

/-! # Lowering both degrees at equality in the power quotient -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Residue Poles

variable {K : Type*} [Field K] {P Q H R U V B W : Plane K} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
variable [CharZero K] [IsAlgClosed K]

open MvPolynomial
namespace Frame

theorem swap_lower (h : Frame P Q) (hv : ¬ Value Q (P^3) 54 800 73 0)
    (A : Plane K → Plane K → Prop) (ha : A P Q)
    (step : ∀ {U V : Plane K} {i : ℕ} (z : K), 1 < i → i ≤ 5 → A U V →
      A (subst (x K) (shiftY i z) U) (subst (x K) (shiftY i z) V)) :
    Lower A := by
  obtain ⟨R,t⟩ := h.tables.2
  obtain ⟨S,u⟩ := table (n := 48*3) (γ := 5) h.mq (by decide) (by decide) t.first
    ((t.second.pow 3).mono (by decide))
  have hr : entry S 73 (72-1) ≠ 0 := by
    intro he
    have hh := (u.forward 800).select_power h.other (by decide) (by decide) (i := 73)
      (by decide) (h.source.swap.power 3) (by
        intro y hy _
        have hw := Cover.two_orders h.mq.border_monic.ne_zero hy
        rw [h.other,h.mq.border_degree] at hw
        constructor <;> omega)
    apply hv
    simpa only [he,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hh
  obtain ⟨V,U,⟨g,hg⟩,hu⟩ := t.power_lower u (by decide) h.source.swap (by decide)
    (G := 288) (H := 192) rfl rfl (by decide) hr (d := 292) (by decide) (by decide)
    (l := 1) rfl (fun V U => Frame U V ∧ A U V) ⟨h,ha⟩
    (fun z hi hi' g => ⟨g.1.shift z (by omega) hi',step z hi hi' g.2⟩)
    (k := 5) (by decide) le_rfl h.lq
  exact ⟨U,V,g,hg,g.levels.mpr hu,hu⟩

end Frame

end J2.Eighteen
