module

public import J2.Split360.Nine.EndChart
public import J2.Split360.Nine.Support
public import J2.Split360.Nine.Odd

/-! # A reverse first variation of degree at most eighteen is impossible -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}
variable {T : Plane K} {u v : K} {p d : K[X]}

private theorem arithmetic (h : Point K E) {s t r : h.O.ValueGroup}
    (hc : s*h.r^180=1) (hm : t*h.r^10750=1)
    (he : t=s^59*((h.r^5)⁻¹^35*r)) : r=h.r^45 := by
  have hh := congrArg (·*h.r^10795) he
  rw [show 10795=10750+45 by rfl,pow_add,← mul_assoc,hm,one_mul] at hh
  rw [hh,← pow_add,show 10750+45=180*59+5*35 by rfl,pow_add,pow_mul,pow_mul,
    inv_pow]
  symm
  calc
    _ = (s*h.r^180)^59*(((h.r^5)^35)⁻¹*(h.r^5)^35)*r := by
      rw [mul_pow]
      exact (show ∀ x y : h.O.ValueGroup, s^59*(x⁻¹*r)*(y*x)=s^59*y*(x⁻¹*x)*r
        from fun _ _ => by ac_rfl) _ _
    _ = _ := by rw [hc,one_pow,one_mul,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h.rp.ne')),one_mul]

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]

theorem forty_five (h : Point K E) (hw : Board P Q T b u v J)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P)))
    (hu : Light.Deep 6 360 (translateY p (atInfinity 360 Q)))
    (hd : (border (last p 216 P)).natDegree=36) :
    h.total 1 (last p 216 P) (last p 360 Q)=h.r^45 := by
  have s := hw.horizontal
  have hp : Bound (axis 1) P ↑(36:ℕ) := (s.minimal.horizontal s.left).bound
  have hq : Bound (axis 1) Q ↑(60:ℕ) := (s.minimal.horizontal_right s.right).bound
  obtain ⟨hf,hf',_⟩ := s.top_orders
  obtain ⟨hm,hm'⟩ := marker_degree h hw
  have he := h.outgoing (by decide : 0 < 1) hf
  rw [hf',one_mul] at he
  have hg := h.outgoing (by decide : 0 < 1) hm
  rw [hm',one_mul] at hg
  have hn : (slice P 36).eval₂ h.ι (h.e^1)⁻¹ ≠ 0 := by
    intro hn
    change (slice P (3*12)).eval₂ h.ι (h.e^1)⁻¹=0 at hn
    rw [hn,map_zero,zero_mul] at he
    exact zero_ne_one he
  have hx := (back h (total_bound s.data.left) ht).whole
    (back h (total_bound s.data.right) hu) h (pow_ne_zero _ h.en)
    (inv_ne_zero (pow_ne_zero _ h.en))
  have hy := last_bound p 216 hp
  have h₀ : (h.crit h.e (last p 216 P)).roots.card=35 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    apply le_antisymm ((natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr
      (fiber_degree hy _ _)))
    have hh := Multiset.card_le_card (h.portion_le 1 (last p 216 P))
    rw [h.portion_card (by decide) (base_nz hd (by decide)),base_degree hd,Point.line,pow_one,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots] at hh
    exact hh
  rw [h₀,map_inv₀,map_pow] at hx
  rw [all_roots h (by decide) hy hd,pow_one]
  apply arithmetic h he hg
  rw [marker_value h _ hp hq hn,Point.cross,hx]
  rfl

omit [IsAlgClosed E] in
theorem forbid (hw : Board P Q T b u v J)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P)))
    (hu : Light.Deep 6 360 (translateY p (atInfinity 360 Q)))
    (hd : (coeffX (last p 216 P) 1 + d*derivative (border (last p 216 P))).natDegree ≤ 18) :
    False := by
  obtain ⟨E,_,_,⟨h⟩⟩ := Pivot.over K
  have s := hw.horizontal
  have dp := last_degree (k:=36) (total_bound s.data.left)
    (s.minimal.horizontal s.left).bound s.top_orders.1
    (by rw [s.top_orders.2.1]) ht
  have dq := last_degree (k:=60) (total_bound s.data.right)
    (s.minimal.horizontal_right s.right).bound hw.rightOrders.1
    (by rw [hw.rightOrders.2.1]) hu
  obtain ⟨a,ha,hj⟩ := last_jac s.minimal.keller (total_bound s.data.left)
    (total_bound s.data.right) ht hu
  exact odd ha hj dp dq (d:=d) (by rwa [drift_form]) (forty_five h hw ht hu dp)

end J2.Split360.Nine
