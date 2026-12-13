module

public import J2.GD.Face

/-! # Negative clocks for arbitrary finite local prefixes -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open GD

variable {K : Type*} [Field K] {P Q : Plane K} {a b E F A B L e : ℤ}
  {f g j : Polynomial K} {J : K} {i : ℕ}

theorem Layer.low_congruence (h : Layer a b E P A f) (hb : 0 < b) :
    b ∣ A+a*f.rootMultiplicity 0 := by
  have he := col_congruence (homogeneous_face _ _ _) (by rw [inward_zero]; omega) h.top.ne
  rw [inward_zero,inward_one,neg_dvd,h.row] at he
  convert dvd_add he (dvd_mul_right b E) using 1
  ring

variable [CharZero K]

theorem GD.eliminate (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) L j)
    (hb : 0 < b) (ha : 0 < A) (he : e < 0) (hf : 0 < f.natDegree)
    (hr : RowRel A (L-a-e) f j) :
    ∃ N D, Negative (-e).toNat A.toNat f N D (b:K) ∧ Character b a N D := by
  induction hn : (A+B+a-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hle := hj.top.le (h.jac_bound k)
    rcases (show L ≤ A+B+a by omega).eq_or_lt with heq|hlt
    · subst L
      rw [add_sub_cancel_right] at hr
      have heq := h.bracket k
      rw [hj.row,← map_intCast (Polynomial.C : K →+* Polynomial K) b] at heq
      refine ⟨_,_,Negative.of_stop (h.ne hb) (hj.ne hb) ha he
        (Int.cast_ne_zero.mpr hb.ne') hr heq,?_⟩
      unfold Character
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (h.ne hb) (k.ne hb)),Nat.cast_add]
      convert dvd_sub (dvd_add (h.low_congruence hb) (k.low_congruence hb))
        (hj.low_congruence hb) using 1
      ring
    · obtain ⟨V,T,B',L',g',j',k',hj',hr',hdrop,_⟩ := local_improve h k hj hb ha hf hr hlt
      exact ih (A+B'+a-L').toNat (by omega) k' hj' hr' rfl

/-- Works on both sides of the diagonal. The external powers E and F
are allowed to have either sign. -/
theorem Layer.negative (h : Layer a b E P A f) (hb : 0 < b) (ha : 0 < A)
    (hf : 0 < f.natDegree) (hn : J ≠ 0)
    (hj : localJac E F P Q = C J*x K^i) (he : b*(E+F-i) < a) :
    ∃ N D, Negative (a-b*(E+F-i)).toNat A.toNat f N D (b:K) ∧ Character b a N D := by
  have hq : Q ≠ 0 := by
    intro hq
    simp only [hq,localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ (X_ne_zero _)) hj.symm
  obtain ⟨B,g,k⟩ := layer_exists a b F hq
  have hl : Layer a b (E+F) (localJac E F P Q) (b*(E+F-i)) (Polynomial.C J) := by
    have hx := (layer_x_pow (K := K) a b i).C_mul hn
    rw [hj]
    constructor <;> rw [show b*(E+F-i)-b*(E+F) = 0-b*i by ring]
    · exact hx.top
    · rw [hx.row,mul_one]
  rw [← neg_sub]
  apply GD.eliminate h k hl hb ha (sub_neg.mpr he) hf
  simp [RowRel]

end J2
