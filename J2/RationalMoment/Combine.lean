module

public import J2.RationalMoment.Decay
public import J2.RationalMoment.Finite
public import J2.Residue.TripleTests

/-! # Combining the two finite points with the degree at infinity -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z : K} {w : Weight}
    {k l i j m n : ℕ} {L : ℤ}

namespace OuterFifteen

omit [CharZero K] [IsAlgClosed K] in
theorem origin (h : OuterFifteen P Q f J) : (slice P 30).eval 0 = 1 := by
  have hd : (f^2).natDegree = 30 := by rw [natDegree_pow,h.degree]
  rw [slice_border,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff]

/-- The order at the main column beats both the loss at the other
finite point and the remaining degree at infinity. -/
theorem vanish (h : OuterFifteen P Q f J) (hz : LightPoint P Q z)
    (hp : CornerBound (dir 1 l) P 10 30) (hl : 1 ≤ l) (hi : i < 128)
    (he : ∀ {B R G : Plane K}, Piece P (G*Q) B R 30 128 → X^i ∣ slice R 29)
    (hj : j ≤ 3) (hw : j/2+6 ≤ i) (hb : Below P Q 30 j) :
    NullResidue P (y K^j*Q) 30 ∧ Test P Q 30 128 i j := by
  obtain ⟨d,hd⟩ := bound_exists (y K^j*Q) (axis 1)
  obtain ⟨n,R,g⟩ := fraction h.height (by decide) hd
  have ha : ((slice P 30)^n).eval 0 ≠ 0 := by simp [h.origin]
  have h₀ := h.origin.trans_ne one_ne_zero
  obtain ⟨B,W,ht,_,hv⟩ := g.jet h.height (by decide) h₀ hd (by decide : 0 < 128)
  have hu : X^i ∣ slice R 29 := (dvd_sub_left
    (dvd_mul_of_dvd_right (he ht) _)).mp ((pow_dvd_pow X hi.le).trans hv)
  have hr : slice R 29 = 0 := by
    by_contra hn
    have h₁ := hz.combine g hn hu
    have h₂ : (slice R 29).natDegree ≤ (slice P 30 ^ n).natDegree+15 := (h.lower hl hp hj).degree hb g hn
    omega
  have hZ : Poly P (y K^j*Q) 30 0 :=
    ⟨h.height,h.origin,_,_,ha,g,by rw [mul_zero]; exact hr⟩
  obtain ⟨T,S,hs,_,hh⟩ := hZ.jet (by decide) (by decide : 0 < 128)
  exact ⟨⟨_,_,fun hx => ha (by rw [hx,eval_zero]),g,hr⟩,
    Test.plain ⟨_,_,hs,by rw [hh i hi,coeff_zero]⟩⟩

theorem tests (h : OuterFifteen P Q f J) (hz : LightPoint P Q z)
    (hp : CornerBound (dir 1 l) P 10 30) (hl : 1 ≤ l) (hi : i < 128)
    (he : ∀ {B R G : Plane K}, Piece P (G*Q) B R 30 128 → X^i ∣ slice R 29)
    (hj : j ≤ 3) (hw : j/2+6 ≤ i) : Test P Q 30 128 i j := by
  have hv (k : ℕ) (hu : k ≤ j) : Below P Q 30 k := by
    induction k with
    | zero => exact Below.start
    | succ k ih =>
      exact Below.succ (ih (by omega))
        (h.vanish hz hp hl hi he (j := k) (by omega) (by omega) (ih (by omega))).1
  exact (h.vanish hz hp hl hi he hj hw (hv j le_rfl)).2

end OuterFifteen

end J2.Poles
