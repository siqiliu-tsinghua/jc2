module

public import J2.Orbit363.Straight
public import J2.Approx.PowerZoom
public import J2.Approx.WeightedLift

/-! # First widths on the split exterior face -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem start (hz : (border (back P)).rootMultiplicity z = m) :
    Starts (center z (back P)) m :=
  row_center_starts (h.table.monic.invert h.table.first).border_ne hz

theorem first_orders (hz : (border (back P)).rootMultiplicity z = m) (hm : 0 < m)
    (ha : 0 < p) (hb : 0 < q) (hle : p*m ≤ q*88)
    (hw : Bound (inward p q) (center z (back P)) (-((p:ℤ)*m))) (w : K) :
    22 ∣ (col (front (center z (back P)) m p q)).rootMultiplicity w := by
  let u : Arc K 3 := ⟨1,p,q,y K+MvPolynomial.C z,z,by decide,
    by exact_mod_cast ha,by exact_mod_cast hb,by simp,by simp [y]⟩
  rw [h.rim] at hz
  have hv := Arc.focus (v := u) (E := 22) h.top (by change 1*22 < (198:ℤ); decide) hm hz hw (by
    change 0 < (q:ℤ)*176-p*m
    rw [sub_pos]
    exact_mod_cast (hle.trans_lt (Nat.mul_lt_mul_of_pos_left (by decide : 88 < 176) hb)))
  have hil : (22:ℤ) ∣ 7*((col (front (center z (back P)) m p q)).rootMultiplicity w:ℤ) :=
    hv.orders_at h.tall (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
      h.jn rfl h.equation (by decide) (by change 3 ≤ 1*(7:ℤ); decide) w
  omega

theorem first_width (hz : (border (back P)).rootMultiplicity z = m)
    (hm : 0 < m) (hn : k*m = 88) :
    Bound (inward k 1) (center z (back P)) (-((k:ℤ)*m)) := by
  let U := center z (back P)
  have hu := h.start hz
  obtain ⟨a,b,ha,hb,hle,hw,hr⟩ := slope hu hm (by decide : 0 < 88)
  rcases hle.eq_or_lt with heq|hlt
  · apply weaken hw hb
    rw [Nat.one_mul]
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [heq,mul_right_comm,hn,mul_comm]
  obtain ⟨hco,hwide⟩ := hr hlt
  let H := front U m a b
  have ht : Split U U H 1 1 m a b := by
    refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp [H]
  have hg : Grid U 0 4 0 := h.grid.center z
  have hz0 : (col H).rootMultiplicity 0 < m :=
    lt_of_le_of_ne ((order_le_degree _ _).trans_eq (ht.degree hb))
      (fun hh => ht.nonzero_center hb hh rfl)
  obtain ⟨s,hs,he,hdiv,_⟩ := hg.tight ha hb (by decide) (by decide : 0 < 22) hco
    (show col (front U m a b) = col H from rfl) (ht.degree hb) hz0
    (hlt.trans_le (Nat.mul_le_mul_left _ (by decide)))
    (fun w _ => h.first_orders hz hm ha hb hle hw w)
  have hss := Nat.le_of_dvd (Nat.sub_pos_of_lt hz0) hdiv
  have hh := Nat.mul_le_mul_left a (hss.trans (Nat.sub_le m _))
  rw [← mul_assoc,he] at hh
  omega

end Sheet

end J2.Orbit363
