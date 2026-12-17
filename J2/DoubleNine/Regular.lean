module

public import J2.DoubleNine.Lift
public import J2.DoubleNine.Expansion

/-! # Degree and regularity of the two remainders -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T E W R : Plane K} {f : Polynomial K} {i j : ℕ} {a b c d u : K} {D : Plane K}

theorem remainder_bound {w : Weight} (hp : Bound w P (9*w 0)) (hq : Bound w Q (12*w 0))
    (ht : Bound w T (3*w 0)) (a b c : K) :
    Bound w (remainder P Q T a b c) (12*w 0) := by
  have hx := bound_x K w
  exact ((((hq.C_mul _).sub ((((hp.mul ht).C_mul _).mono (by omega)).sub
    ((ht.pow 4).mono (by omega)))).sub ((((hx.pow 3).mul hp).C_mul _).mono (by omega))).sub
    ((((hx.pow 6).mul (ht.pow 2)).C_mul _).mono (by omega))).sub
    ((((hx.pow 9).mul ht).C_mul _).mono (by omega))

theorem degrees (hp : Bound ordinary P 9) (hq : Bound ordinary Q 12)
    (ht : Level (dir 1 1) T 3) (he : P-T^3 = x K^5*E)
    (hd : remainder P Q T a b c = x K^10*D) :
    (border E).natDegree ≤ 4 ∧ (border D).natDegree ≤ 2 := by
  have hs : Level (dir 1 1) (P-T^3) 9 := (Cover.diag hp).sub (ht.pow 3)
  have hr : Level (dir 1 1) (remainder P Q T a b c) 12 :=
    remainder_bound (Cover.diag hp) (Cover.diag hq) ht a b c
  rw [he] at hs
  rw [hd] at hr
  constructor
  · by_cases hz : border E = 0
    · simp [hz]
    have := Bound.first_row hs hz
    omega
  · by_cases hz : border D = 0
    · simp [hz]
    have := Bound.first_row hr hz
    omega

open OneNinetySix

theorem regular_zero {n m : ℕ} (hn : m < n)
    (h : Bound (inward 4 1) (subst (x K) (undo c d) (x K^m*D)) (-(n:ℤ))) :
    (border D).eval 0 = 0 := by
  rw [map_mul,map_pow,subst_x] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero,← show border (subst (x K) (undo c d) D) =
    border D by simp [border_subst,undo],← entry_row]
  by_contra he
  have hs := h _ (mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right] at hs
  omega

theorem regular [CharZero K] [IsAlgClosed K] {L : Polynomial K}
    (h : Model P Q L c d) (hp : Starts P 3) (hq : Starts Q 4)
    (he : P-T^3 = x K^5*E) (hd : remainder P Q T a b u = x K^10*D) :
    (border E).eval 0 = 0 ∧ (border D).eval 0 = 0 := by
  let φ := subst (x K) (undo c d)
  have hs : Starts (φ P) (3*1) := hp.shift (by simp [undo])
  have ha : φ P-(φ T)^3 = x K^5*φ E := by
    rw [← map_pow,← map_sub,he,map_mul,map_pow]
    simp [φ]
  have hb : Bound (inward 5 2) (φ T) (-5) :=
    (starts_pow hs ha (by decide) (by decide)).power_bound hs (by decide) (by decide)
      (a := 5) (b := 2) (h.deep hp hq) ⟨_,ha⟩ (by decide) (by decide)
  have ht : Bound (inward 4 1) (φ T) (-3) := by
    intro i hi
    have := hb i hi
    rw [wt_inward] at this ⊢
    omega
  constructor
  · apply regular_zero (c := c) (d := d) (by decide : 5 < 9)
    rw [← he,map_sub,map_pow]
    exact h.left.reg.sub (ht.pow 3)
  · apply regular_zero (c := c) (d := d) (by decide : 10 < 12)
    rw [← hd]
    simp only [remainder,map_sub,map_mul,map_pow,subst_x,subst_C]
    exact remainder_bound h.left.reg h.right.reg ht a b u

end J2.DoubleNine
