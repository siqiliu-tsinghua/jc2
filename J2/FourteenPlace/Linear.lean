module

public import J2.Fourteen.Back
public import J2.Fourteen.Stem

/-! # The order-four and order-five coefficients under the first variation -/

@[expose] public section
noncomputable section
namespace J2.FourteenPlace
open Polynomial Residue Fourteen

variable {K : Type*} [Field K] {P Q H Z : Plane K}
    {f g A B W R S : K[X]} {v c J z : K} {i j k n : ℕ}
open GD

theorem low_motion (h : Agree 6 g (f*R)) (hf : f.eval 0 ≠ 0)
    (ht : Agree 6 (C v*(55*g-4*GD.radial g)+C c*(X^3*f))
      (f*S+C v*(44*f-4*GD.radial f)*R)) :
    Agree 6 S (C v*(11*R-4*GD.radial R)+C c*X^3) := by
  have hh := h.radial
  have he : GD.radial (f*R) = GD.radial f*R+f*GD.radial R := by
    rw [GD.radial,derivative_mul,GD.radial,GD.radial]
    ring
  rw [he] at hh
  rw [Agree,← xpow_cancel (f := f) hf]
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := hh
  obtain ⟨W,hW⟩ := ht
  refine ⟨C v*(55*U-4*V)-W,?_⟩
  linear_combination C v*55*hU-C v*4*hV-hW

theorem motion_values
    (h : Agree 6 S (C v*(11*R-4*GD.radial R)+C c*X^3)) :
    S.coeff 4 = -5*v*R.coeff 4 ∧ S.coeff 5 = -9*v*R.coeff 5 := by
  have he (i : ℕ) (hi : i < 6) (hne : i ≠ 3) :
      S.coeff i = v*(11*R.coeff i-4*(i:K)*R.coeff i) := by
    rw [h.coeff hi,coeff_add,coeff_C_mul,coeff_C_mul,coeff_sub,coeff_X_pow,
      ite_eq_right hne,← map_ofNat C (n := 11),← map_ofNat C (n := 4),coeff_C_mul,coeff_C_mul,
      radial_coeff]
    ring
  rw [he 4 (by decide) (by decide),he 5 (by decide) (by decide)]
  push_cast
  constructor <;> ring

theorem fifth [CharZero K] [IsAlgClosed K] {a b : K} (ha : a ≠ 0)
    (h : Angle (C a*f) (C b*g) J) (hr : Agree 6 g (f*R)) : R.coeff 5 ≠ 0 := by
  obtain ⟨w,hw⟩ := Angle.stem (F := C a*f) (G := C b*g) (J := J) (RingHom.id K)
    Function.injective_id (by simpa using h)
  have hn := h.nonzero hw.jet (by decide : 5 < 25) (.inr rfl)
  have he := ((hw.fourth.symm.mul (Agree.refl w)).trans
    (show Agree 25 (w^4*w) (C b*g) by rw [← pow_succ]; exact hw.fifth)).lower (by decide : 6 ≤ 25)
  have hl := he.trans ((Agree.refl (C b)).mul hr)
  rw [show C a*f*w = f*(C a*w) by ring,
    show C b*(f*R) = f*(C b*R) by ring,Agree,← mul_sub,xpow_cancel (f := f) (by
      have hc := h.first
      rw [coeff_zero_eq_eval_zero,eval_mul] at hc
      exact right_ne_zero_of_mul (hc.trans_ne one_ne_zero))] at hl
  have hu := (show Agree 6 (C a*w) (C b*R) from hl).coeff (by decide : 5 < 6)
  rw [coeff_C_mul,coeff_C_mul] at hu
  exact right_ne_zero_of_mul (hu.symm.trans_ne (mul_ne_zero ha hn))

theorem linear [CharZero K] [IsAlgClosed K] (h : Fourteen.Terminal A B J)
    (hp : X ∣ f) (hq : X ∣ g) (hv : Variation 8 A B f g)
    (hl : f.natDegree ≤ 12) (ht : f.coeff 12 ≠ 0)
    (hr : Agree 6 (reflect 15 B) (reflect 12 A*R))
    (hs : Agree 6 (reflect 15 g) (reflect 12 A*S+reflect 12 f*R)) :
    (S.coeff 4 = 0 → R.coeff 4 = 0) ∧ S.coeff 5 ≠ 0 := by
  obtain ⟨v,c,hv,hf,hg⟩ := h.first hp hq hv hl ht
  have h₁ : reflect 12 f = C v*(44*reflect 12 A-4*GD.radial (reflect 12 A)) := by
    rw [hf,rev_move h.da.le,back]
    norm_num only [Nat.cast_ofNat]
    ring
  have h₂ : reflect 15 g = C v*(55*reflect 15 B-4*GD.radial (reflect 15 B))+
      C c*(X^3*reflect 12 A) := by
    rw [hg,reflect_add,reflect_C_mul,show reflect 15 A = X^3*reflect 12 A from
      ElevenFive.rev_raise h.da.le 3,Fourteen.move,← map_ofNat C (n := 4),
      ← map_natCast C (n := 5),reflect_C_mul,reflect_sub,reflect_C_mul,
      reflect_C_mul,reflect_radial h.db.le]
    norm_num only [map_natCast,map_ofNat,Nat.cast_ofNat]
    ring
  rw [h₁,h₂] at hs
  have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by
    rw [h.da]; decide : 0 < A.natDegree))
  have he : (reflect 12 A).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by decide),Nat.sub_zero,
      ← h.da,coeff_natDegree]
    exact ha
  obtain ⟨h₄,h₅⟩ := motion_values (low_motion hr he hs)
  have hn := fifth (inv_ne_zero ha) h.reverse hr
  rw [h₄,h₅]
  constructor
  · exact fun hz => (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hv)
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hv) hn

end J2.FourteenPlace
