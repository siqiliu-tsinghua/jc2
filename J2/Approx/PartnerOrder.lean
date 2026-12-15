module

public import J2.Approx.Other
public import J2.Approx.Unit

/-! # Weighted power errors at a light point controlled by the other component -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K} {z J : K} {g : K[X]}
    {r s l k m c a E F n i : ℕ}

/-- Carry a unit multiplier on the other component through shifts
determined by a single member of the pair. -/
theorem Shifts.partner_unit (path : Shifts r s l k Q Q U V) (hp : Starts P m)
    (hj : Source Q P E F c) (hw : Starts W 0) (hr : PowerRow n (W*P) i g) :
    ∃ T D, Starts T m ∧ Source U T E F c ∧ Starts D 0 ∧ PowerRow n (D*T) i g := by
  induction path with
  | refl => exact ⟨P,W,hp,hj,hw,hr⟩
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨T,D,hT,hh,hD,h⟩ := ih
    have hx : border (shiftY a z) = X := by simp [shiftY,t.ap.ne']
    exact ⟨_,_,hT.shift hx,hh.shear a z,hD.shift hx,by rw [← map_mul]; exact h.shift t.ap z⟩

theorem PowerRow.order_partner [CharZero K] [IsAlgClosed K] (h : PowerRow n (W*P) i g)
    (hn : 1 < n) (hm : 0 < m) (hw : (border W).eval z ≠ 0)
    (hp : Starts (center z P) (n*m)) (hq : Starts (center z Q) k)
    (hj : localJac E F (center z Q) (center z P) = MvPolynomial.C J*x K^(E+F-c))
    (hj' : J ≠ 0) (he : a*k = E) (hf : a*(n*m) = F) (hc : c*k < E) (hk : 0 < k)
    (test : GD.lightTest E c k = false) :
    (n-1)*m ≤ g.rootMultiplicity z ∨ a*(n*m) ≤ i+a*g.rootMultiplicity z := by
  have hca : c < a := Nat.lt_of_mul_lt_mul_right (hc.trans_eq he.symm)
  have hce := (Nat.le_mul_of_pos_right c hk).trans hc.le
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower hq hk hc hj hj' test
  have hu : Bound (inward a 1) U (-((a:ℤ)*k)) :=
    weaken (v := 1) hb hk (by rw [he,one_mul])
  have hj'' : Source (center z Q) (center z P) E F c := by
    refine ⟨J,?_⟩
    rw [← Nat.cast_add,← Nat.cast_sub (by omega : c ≤ E+F),Int.toNat_natCast,hj]
  have wh : (border (center z W)).eval 0 ≠ 0 := by
    rw [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact hw
  have hs' : Starts (center z W) 0 :=
    ⟨fun hz => wh (by rw [hz,eval_zero]),xt_zero wh⟩
  have h' := h.at_center z
  rw [map_mul] at h'
  obtain ⟨T,D,hT,hjT,hD,hr⟩ := path.partner_unit hp hj'' hs' h'
  have hv := hjT.partner_bound he hca.le hk (by omega) hs hu
  rw [← hf,Nat.cast_mul] at hv
  have hd := hD.mul hT
  rw [zero_add] at hd
  have ht := hr.initial_order (a := a) (b := 1) hn hm hd
    (((nonpos D a 1).mul hv).mono (by simp)) (by decide)
  rwa [one_mul,← rootMultiplicity_eq_natTrailingDegree] at ht

end J2
