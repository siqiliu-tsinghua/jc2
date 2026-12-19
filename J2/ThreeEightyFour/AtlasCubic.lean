module

public import J2.ThreeEightyFour.Atlas.Seventeen.Unit
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate0
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate1
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate2
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate3
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate4
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate5
public import J2.ThreeEightyFour.Atlas.Seventeen.Isolate6
public import J2.ThreeEightyFour.AtlasThree

/-! # Elimination of the cubic coefficient in the degree-six case -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Check.Box

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

namespace Seventeen

private theorem readQuad {g h : Form} {k x y z t r s : K} {i j l : ℕ} (ht : t ≠ 0)
    (hr : Form.eval (env k (x/t) (y/t) (z/t)) g = r/t)
    (hs : Form.eval (env k (x/t) (y/t) (z/t)) h = s/t)
    (hh : r*s+(scalar k 43 i*y+scalar k 43 j*z+scalar k 43 l*t)*t = 0) :
    Form.eval (env k (x/t) (y/t) (z/t)) (quadForm g h i j l) = 0 := by
  let e := env k (x/t) (y/t) (z/t)
  have u (n : ℕ) : Form.eval e (Form.series 43 n) = scalar k 43 n :=
    series_at e k rfl _ _
  change Form.eval e g = r/t at hr
  change Form.eval e h = s/t at hs
  change Form.eval e _ = _
  simp only [quadForm,Form.eval_add,Form.eval_mul,hr,hs,u,Form.eval_third,Form.eval_fourth]
  change r/t*(s/t)+(scalar k 43 i*(y/t)+scalar k 43 j*(z/t)+scalar k 43 l) = 0
  field_simp
  linear_combination hh

variable [CharP K 43] [Infinite K]

theorem cubic (k : K) (root : Reads k equation 0)
    (h : Lower 6 (poly k 43 aData) (poly k 43 dData) P T F) : P.coeff 3 = 0 := by
  by_contra ht
  let e := env k (P.coeff 0/P.coeff 3) (P.coeff 1/P.coeff 3) (P.coeff 2/P.coeff 3)
  have he : Form.eval e equation = 0 := by
    exact (series_at e k rfl 43 _).trans ((root 0).trans (by rw [eval_zero]))
  have h₀ : Form.eval e .snd = P.coeff 0/P.coeff 3 := by rw [Form.eval_snd]; rfl
  have h₁ : Form.eval e .third = P.coeff 1/P.coeff 3 := by rw [Form.eval_third]; rfl
  have h₂ : Form.eval e .fourth = P.coeff 2/P.coeff 3 := by rw [Form.eval_fourth]; rfl
  have h₃ : Form.eval e 1 = P.coeff 3/P.coeff 3 := by rw [Form.eval_ofNat,Nat.cast_one,div_self ht]
  have hz : Zeroes e conditions := by
    exact ⟨he,
      readQuad ht h₀ h₀ (isolate0 k root h),
      readQuad ht h₀ h₁ (isolate1 k root h),
      readQuad ht h₁ h₁ (isolate2 k root h),
      readQuad ht h₀ h₂ (isolate3 k root h),
      readQuad ht h₁ h₂ (isolate4 k root h),
      readQuad ht h₂ h₂ (isolate5 k root h),
      readQuad ht h₀ h₃ (isolate6 k root h),trivial⟩
  have hx : Form.eval e 1 = 0 := (hz.infer_rows (by decide) (by decide) unit_check).1
  rw [Form.eval_ofNat,Nat.cast_one] at hx
  exact one_ne_zero hx

end Seventeen

end J2.ThreeEightyFour.Atlas
