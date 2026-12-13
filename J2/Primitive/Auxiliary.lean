module

public import J2.Primitive.Correction

/-! # Preserve the leading bracket independently at the mother and daughter slopes -/

@[expose] public section
noncomputable section
namespace J2.Primitive
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {P Q V : Plane K} {r s : ℕ}
  {D B c a b d E F L : ℤ} {f g p q j j₀ h h₀ v : Polynomial K}

/-- A row-level test for primitivity. It only concerns commuting polynomials. -/
def Rigid (r : ℕ) (D : ℤ) (p : Polynomial K) : Prop :=
  ∀ ⦃B : ℤ⦄ ⦃v : Polynomial K⦄, v ≠ 0 → RowRel (r*D) B p v → D ∣ B

theorem start (hq : Layer a b F Q L q)
    (hj : Layer a b (E+F) (localJac E F P Q) c j) (hr : 0 < r) :
    Layer a b (E+r*F) (localJac E (r*F) P (Q^r)) (((r:ℤ)-1)*L+c)
      (Polynomial.C (r:K)*(q^(r-1)*j)) := by
  have ht := (((hq.pow (r-1)).mul hj).C_mul (Nat.cast_ne_zero.mpr hr.ne' : (r:K) ≠ 0))
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
    show ((r:ℤ)-1)*F+(E+F) = E+r*F by ring] at ht
  rw [localJac_pow,mul_assoc (r:Plane K)]
  rw [map_natCast] at ht
  exact ht

theorem eliminate (hr : 0 < r) (hs : 0 < s) (hc : Nat.Coprime r s)
    (hd : 0 < D) (he : 0 < d) (hu : 0 < c)
    (hp : Layer 0 1 (r*D) P (r*D) p) (hq : Layer 0 1 (s*D) Q (s*D) q)
    (hj : Layer 0 1 (r*D+s*D) (localJac (r*D) (s*D) P Q) c j₀)
    (hrel : RowRel (r*D) (s*D) p q) (hprim : Rigid r D p)
    (hf : Layer a b (r*D) P (r*d) f) (hg : Layer a b (s*D) Q (s*d) g)
    (hj' : Layer a b (r*D+s*D) (localJac (r*D) (s*D) P Q) L j)
    (hv : Layer 0 1 (r*(s*D)) V B v) (ht : B ≤ r*(s*D))
    (h₀ : Layer 0 1 (r*D+r*(s*D)) (localJac (r*D) (r*(s*D)) P V)
      (((r:ℤ)-1)*(s*D)+c) h₀)
    (h₁ : Layer a b (r*D+r*(s*D)) (localJac (r*D) (r*(s*D)) P V)
      (((r:ℤ)-1)*(s*d)+L) h) :
    ∃ R : Plane K, Bound (inward 0 1) R ((((r:ℤ)-1)*s-r)*D+c-r*(s*D)) ∧
      Layer a b (r*D+r*(s*D)) (localJac (r*D) (r*(s*D)) P R)
        (((r:ℤ)-1)*(s*d)+L) h := by
  induction hn : (B-(((r:ℤ)-1)*s-r)*D-c).toNat using Nat.strong_induction_on
      generalizing V B v with
  | h n ih =>
    by_cases hle : B ≤ (((r:ℤ)-1)*s-r)*D+c
    · exact ⟨V,hv.top.bound.mono (by omega),h₁⟩
    have hlt : ((r:ℤ)-1)*(s*D)+c < r*D+B+0 := by
      linear_combination lt_of_not_ge hle
    have hrv := hp.rel hv h₀ hlt
    obtain ⟨i,l,hb,hil⟩ := represent hr hs hc hd (hprim (hv.ne (by decide)) hrv)
      (by omega) ht
    have hrp : RowRel (r*D) (r*D) p p := rfl
    have hw := (hp.pow i).mul (hq.pow l)
    have hw' := (hrp.pow i).mul (hrel.pow l)
    rw [← hb] at hw hw'
    obtain ⟨z,hz,hz'⟩ := hrv.unique hw' (mul_pos (Nat.cast_pos.mpr hr) hd).ne'
      (hp.ne (by decide)) (hv.ne (by decide)) (hw.ne (by decide))
    have hw'' := (hw.pad ht).C_mul hz
    rw [← hz'] at hw''
    have hm := h₀.sub_lower (lower hp hq hj hd hb ht hil z)
    have hm' := h₁.sub_lower (lower hf hg hj' he hb ht hil z)
    rw [← localJac_sub] at hm hm'
    have hx := hv.drop hw'' (by decide)
    obtain ⟨B',v',hv'⟩ := layer_exists 0 1 (r*(s*D)) (show V-_ ≠ 0 by
      intro hvz
      rw [hvz] at hm
      exact hm.top.nonzero (by simp [localJac,radial]))
    have hdrop := hv'.top.le hx
    exact ih _ (by omega) hv' (by omega) hm hm' rfl

end J2.Primitive
