module

public import J2.Approx.PowerZoom
public import J2.Residue.Two
public import J2.Moment.Orders
public import J2.GD.Light

/-! # Transferring the GD light-center estimate from the other component -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {m n a k l r s E F c : ℕ} {z J : K}

theorem Shifts.partner (h : Shifts r s l k Q Q U V) (hp : Starts P m)
    (hj : Source Q P E F c) :
    ∃ T, Starts T m ∧ Source U T E F c ∧
      ∀ {q : ℕ} {f : Polynomial K}, PowerRow n P q f → PowerRow n T q f := by
  induction h with
  | refl => exact ⟨P,hp,hj,fun h => h⟩
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨T,hs,hh,hw⟩ := ih
    exact ⟨_,hs.shift (show border (shiftY a z) = X by simp [shiftY,t.ap.ne']),
      hh.shear a z,fun h => (hw h).shift t.ap z⟩

variable [CharZero K]

theorem Residue.Source.partner_bound (hj : Source Q P E F c) (he : a*k = E)
    (hc : c ≤ a) (hk : 0 < k) (ha : 0 < a) (hq : Starts Q k)
    (hb : Bound (inward a 1) Q (-((a:ℤ)*k))) : Bound (inward a 1) P (-(F:ℤ)) := by
  have hs := hj.change (a := a) (b := 1) (k := k)
    (by have := Nat.le_mul_of_pos_right a hk; omega) (by omega) hb
  rw [one_mul,one_mul,Nat.cast_one,one_mul,he,Nat.sub_self] at hs
  apply Moment.order_bound
  apply numerator _ (hs.zero (by omega))
  have hd := hq.column_degree ha (by decide) hb
  exact hk.trans_eq hd.symm

theorem PowerContact.of_partner [IsAlgClosed K]
    (hp : Starts (center z P) m) (hq : Starts (center z Q) k)
    (hj : localJac E F (center z Q) (center z P) = MvPolynomial.C J*x K^(E+F-c))
    (hn : J ≠ 0) (he : a*k = E) (hf : a*m = F) (hc : c*k < E) (hk : 0 < k)
    (test : GD.lightTest E c k = false) :
    ∃ T, PowerContact n P z m a 1 T := by
  have hca : c < a := Nat.lt_of_mul_lt_mul_right (hc.trans_eq he.symm)
  have hce := (Nat.le_mul_of_pos_right c hk).trans hc.le
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower hq hk hc hj hn test
  have hu : Bound (inward a 1) U (-((a:ℤ)*k)) :=
    weaken (v := 1) hb hk (by rw [he,one_mul])
  have hj' : Source (center z Q) (center z P) E F c := by
    refine ⟨J,?_⟩
    rw [← Nat.cast_add,← Nat.cast_sub (by omega : c ≤ E+F),Int.toNat_natCast,hj]
  obtain ⟨T,ht,hj'',hw⟩ := path.partner (n := n) hp hj'
  have hv := hj''.partner_bound he hca.le hk (by omega) hs hu
  rw [← hf,Nat.cast_mul] at hv
  exact ⟨T,ht,hv,fun hr => hw (hr.at_center z)⟩

end J2
