module

public import J2.Local.Improve

/-! # The auxiliary differential equation after a local change of weight -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K}
  {a b E F A B L e : ℤ} {f g j S : Polynomial K}

theorem layer_stop_congruence (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) (A+B+a) j)
    (hb : 0 < b) (hs : S ≠ 0) (he : f*g = j*S) :
    b ∣ a*((S.natDegree:ℤ)-1) := by
  have heq := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul (h.ne hb) (k.ne hb),
    Polynomial.natDegree_mul (hj.ne hb) hs] at heq
  have heq' : (f.natDegree:ℤ)+g.natDegree = j.natDegree+S.natDegree := by omega
  have hd := dvd_sub (dvd_add (h.congruence hb) (k.congruence hb)) (hj.congruence hb)
  convert hd using 1
  linear_combination -a*heq'

variable [CharZero K]

theorem local_stop (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) (A+B+a) j)
    (hb : 0 < b) (ha : 0 < A) (he : 0 < e)
    (hr : RowRel A (A+B+a-a-e) f j) :
    ∃ S : Polynomial K, Clock e.toNat A.toNat f S (-(b:K)) ∧
      b ∣ a*((S.natDegree:ℤ)-1) := by
  rw [add_sub_cancel_right] at hr
  have heq := h.bracket k
  rw [hj.row,← map_intCast (Polynomial.C : K →+* Polynomial K) b] at heq
  obtain ⟨S,hS,hc⟩ := clock_of_stop (h.ne hb) (k.ne hb) (hj.ne hb)
    ha he (Int.cast_ne_zero.mpr hb.ne') hr heq
  exact ⟨S,hc,layer_stop_congruence h k hj hb hc.nonzero hS⟩

theorem local_eliminate (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) L j)
    (hb : 0 < b) (ha : 0 < A) (he : 0 < e) (hf : 0 < f.natDegree)
    (hr : RowRel A (L-a-e) f j) :
    ∃ S : Polynomial K, Clock e.toNat A.toNat f S (-(b:K)) ∧
      b ∣ a*((S.natDegree:ℤ)-1) := by
  induction hn : (A+B+a-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hle := hj.top.le (h.jac_bound k)
    rcases (show L ≤ A+B+a by omega).eq_or_lt with heq|hlt
    · subst L
      exact local_stop h k hj hb ha he hr
    · obtain ⟨V,T,B',L',g',j',k',hj',hr',hdrop,_⟩ := local_improve h k hj hb ha hf hr hlt
      exact ih (A+B'+a-L').toNat (by omega) k' hj' hr' rfl

end J2
