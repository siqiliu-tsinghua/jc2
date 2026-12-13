module

public import J2.TwoTwenty.Projective

/-! # The normalized one-parameter systems in characteristic 31 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {E : Type*} [Field E] {k f : Polynomial E} {a b : E} {m n : ℕ}

local notation "L" => Good.linear

def family (m n : ℕ) (t : E) := L 1^m * L t^n

def Fits (m n : ℕ) (t : E) :=
  Possible (family (m*21%31) (n*21%31) t).coeff (family (m*12%31) (n*12%31) t).coeff

theorem Possible.dilate (hw : Possible k.coeff f.coeff) (ha : a ≠ 0) :
    Possible (Good.dilate a k).coeff (Good.dilate a f).coeff :=
  (hw.turn ha).congr (fun _ _ => (Good.coeff_dilate ..).symm)
    (fun _ _ _ => (Good.coeff_dilate ..).symm)

theorem dilate_linear (d a : E) : Good.dilate d (L a) = L (a*d) := by
  rw [Good.linear,map_add,map_one,map_mul,Good.dilate_C,Good.dilate_X,← mul_assoc,← map_mul]
  rfl

variable [CharP E 31]

theorem pow31 (h : k.coeff 0 = 1) : GD.Agree 31 (k^31) 1 := by
  have he : X ∣ k-1 := X_dvd_iff.mpr (by rw [coeff_sub,h,coeff_one_zero,sub_self])
  have ht := pow_dvd_pow_of_dvd he 31
  rw [sub_pow_expChar,one_pow] at ht
  exact ht

theorem mod31 (h : k.coeff 0 = 1) (i : ℕ) : GD.Agree 31 (k^i) (k^(i%31)) := by
  have he := (GD.Agree.refl (k^(i%31))).mul ((pow31 h).pow (i/31))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at he
  exact he

theorem power31 (hu : k.coeff 0 = 1) (hf : GD.Agree 31 (k^3) f) (i : ℕ) :
    GD.Agree 31 (k^(3*i%31)) (f^i) := by
  apply (mod31 hu (3*i)).symm.trans
  rw [pow_mul]
  exact hf.pow i

theorem family_power (m n i : ℕ) (t : E) :
    GD.Agree 31 ((family m n t)^i) (family (m*i%31) (n*i%31) t) := by
  rw [family,family,mul_pow,← pow_mul,← pow_mul]
  exact (mod31 (Good.linear_zero _) _).mul (mod31 (Good.linear_zero _) _)

theorem Possible.fits (hw : Possible k.coeff (k^5).coeff) (hk : k.coeff 0 = 1)
    (ha : a ≠ 0) (hf : GD.Agree 31 (k^3) (L a^m*L b^n)) : Fits m n (b/a) := by
  have hh := Good.agree_stretch hf a⁻¹
  change GD.Agree 31 (Good.dilate a⁻¹ (k^3)) (Good.dilate a⁻¹ (L a^m*L b^n)) at hh
  rw [map_pow,map_mul,map_pow,map_pow,dilate_linear,dilate_linear,mul_inv_cancel₀ ha,
    ← div_eq_mul_inv] at hh
  have hz : (Good.dilate a⁻¹ k).coeff 0 = 1 := by simp [Good.coeff_dilate,hk]
  have h₁ := (power31 hz hh 21).trans (family_power m n 21 (b/a))
  have h₂ := (power31 hz hh 12).trans (family_power m n 12 (b/a))
  have he := hw.dilate (inv_ne_zero ha)
  rw [map_pow] at he
  rw [show 3*21%31 = 1 by rfl,pow_one] at h₁
  exact he.congr (fun i hi => h₁.coeff (by omega : i < 31)) (fun _ _ hi => h₂.coeff hi)

structure Ordinary (E : Type*) [Field E] : Prop where
  ten : ∀ t : E, Fits 10 3 t → t = 1
  two : ∀ t : E, Fits 2 3 t → False
  mixed : ∀ t : E, t ≠ 0 → t ≠ 1 → cubic 1 t = 0 → Fits 10 2 t → False

theorem Ordinary.exception (ho : Ordinary E) (hw : Possible k.coeff (k^5).coeff)
    (hk : k.coeff 0 = 1) (hf : GD.Agree 31 (k^3) f) (hc : Candidate f) :
    ∃ a : E, a ≠ 0 ∧ f = L a^13 := by
  cases hc with
  | ten a b ha =>
    have hb := (div_eq_one_iff_eq ha).mp (ho.ten _ (hw.fits hk ha hf))
    subst b
    exact ⟨_,ha,by rw [← pow_add]⟩
  | two a b ha => exact (ho.two _ (hw.fits hk ha hf)).elim
  | mixed a b ha hb hab ht =>
    refine (ho.mixed _ (div_ne_zero hb ha) (mt (div_eq_one_iff_eq ha).mp hab.symm)
      ?_ (hw.fits hk ha hf)).elim
    unfold cubic at ht ⊢
    field_simp
    linear_combination ht

end J2.TwoTwenty
