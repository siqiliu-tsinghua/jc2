module

public import J2.Poles.Three
public import J2.Eightfold.AngleLaw

/-! # The quartic clock for the two ninefold points and a triple point -/

@[expose] public section
noncomputable section
namespace J2.NineSides
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

/-- The three prescribed derivatives of a quartic clock constrain
the ratio of the distances from the light point. -/
theorem spacing (h : Clock 4 21 f g 1) (hd : f.natDegree = 21)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h₀ : f.rootMultiplicity 0 = 9) (h₁ : f.rootMultiplicity b = 9)
    (h₂ : f.rootMultiplicity c = 3) :
    c^2+(b-c)^2 = -5*c*(b-c) := by
  have ht (t : K) {k : ℕ} (hs : f.rootMultiplicity t = k) (hk : 0 < k) :
      1 ≤ g.rootMultiplicity t ∧ (4*(k:K)-21)*(derivative g).eval t = 1 := by
    obtain ⟨hm,he⟩ := h.at_root ((rootMultiplicity_pos h.nz).mp (hs.symm ▸ hk))
    exact ⟨(rootMultiplicity_pos h.nonzero).mpr hm,by simpa [hs] using he⟩
  obtain ⟨h₀',e₀⟩ := ht _ h₀ (by decide)
  obtain ⟨h₁',e₁⟩ := ht _ h₁ (by decide)
  obtain ⟨h₂',e₂⟩ := ht _ h₂ (by decide)
  obtain ⟨T,hT⟩ := three_dvd h.nonzero hb hc hbc h₀' h₁' h₂'
  simp only [pow_one] at hT
  have hn := h.nonzero
  rw [hT] at hn
  have hd' : g.natDegree = 3+T.natDegree := by
    rw [hT,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      (monic_X.mul (monic_X_sub_C _)).natDegree_mul (monic_X_sub_C _),
      monic_X.natDegree_mul (monic_X_sub_C _)]
    simp
  have he := h.degree (by omega) (by omega)
  obtain ⟨u,v,hv⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show T.natDegree ≤ 1 by omega)
  norm_num [hT,hv,derivative_mul,derivative_sub] at e₀ e₁ e₂
  linear_combination (3*(b-c)^2*e₀+3*c^2*e₁-5*b^2*e₂)/2

def ratio (u v : K) := (u^2+v^2)/(u*v)

omit [CharZero K] in
theorem ratio_eq {x y : K} (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : u*y = v*x) : ratio u v = ratio x y := by
  unfold ratio
  field_simp
  linear_combination (u*x-v*y)*he

omit [CharZero K] in
theorem ratio_fifth (hu : u ≠ 0) (hv : v ≠ 0) :
    ratio (u^5) (v^5) = ratio u v*((ratio u v)^4-5*(ratio u v)^2+5) := by
  unfold ratio
  field_simp
  ring

omit [CharZero K] in
theorem ratio_thirteen (hu : u ≠ 0) (hv : v ≠ 0) (he : u^2+v^2 = -5*u*v) :
    ratio (u^13) (v^13) = -701260565 := by
  let r := ratio u v
  have hr : r = -5 := by
    unfold r ratio
    rw [div_eq_iff (mul_ne_zero hu hv)]
    linear_combination he
  calc
    _ = r^13-13*r^11+65*r^9-156*r^7+182*r^5-91*r^3+13*r := by
      unfold r ratio
      field_simp
      ring
    _ = _ := by rw [hr]; norm_num

/-- The opposite-angle law and the parent clock prescribe incompatible
power sums of the same ratio. -/
theorem conflict (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : u^2+v^2 = -5*u*v) (hp : a^5*v^13 = b^5*u^13)
    (ho : Eightfold.Angle.Opposite a b) : False := by
  have hh := ratio_eq (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    (pow_ne_zero _ hu) (pow_ne_zero _ hv) hp
  rw [ratio_fifth ha hb,ratio_thirteen hu hv he] at hh
  rcases mul_eq_zero.mp ho with h|h
  · simp [ratio,h] at hh
  have h₂ : (ratio a b)^2 = 972/343 := by
    unfold ratio
    field_simp
    linear_combination h
  rw [show (ratio a b)^4 = ((ratio a b)^2)^2 by ring,h₂] at hh
  have h₃ := congrArg (fun x : K => x^2) hh
  rw [mul_pow,h₂] at h₃
  norm_num at h₃

end J2.NineSides
