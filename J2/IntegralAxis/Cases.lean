module

public import J2.IntegralAxis.Step

/-! # Normal forms of the two nondegenerate cases and the integral resonances -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem Root.dilate (h : Root k f g φ) (hr : r ≠ 0) :
    Root k (Good.dilate r f) (Good.dilate r g) (Good.dilate r φ) := by
  have hc : Agree (7*k-1) (Good.dilate r f) (Good.dilate r (φ^3)) :=
    Good.agree_stretch h.cube r
  have hd : Agree (7*k-1) (Good.dilate r g) (Good.dilate r (φ^4)) :=
    Good.agree_stretch h.fourth r
  rw [map_pow] at hc hd
  refine ⟨(Good.dilate_degree ..).trans h.df,(Good.dilate_degree ..).trans h.dg,
    by simp [Good.coeff_dilate,h.base],by simp [Good.coeff_dilate,h.center],hc,hd,?_⟩
  rw [← map_pow,← map_pow]
  intro he
  apply h.distinct
  ext i
  have hi := congrArg (fun F : Polynomial K => F.coeff i) he
  rw [Good.coeff_dilate,Good.coeff_dilate] at hi
  exact mul_right_cancel₀ (pow_ne_zero _ hr) hi

theorem Reduced.dilate (h : Reduced k s u a b c f g φ) (hr : r ≠ 0) :
    Reduced k s (u*r) (a/r) b (c*r) (Good.dilate r f) (Good.dilate r g) (Good.dilate r φ) := by
  refine ⟨h.toRoot.dilate hr,?_,?_⟩
  · simpa [hr] using h.nonzero
  have hx : Agree (2*k+2) (law k s u a b c φ) 0 := by
    rw [Agree,sub_zero]; exact h.action
  have hy : Agree (2*k+2) (Good.dilate r (law k s u a b c φ)) (Good.dilate r 0) :=
    Good.agree_stretch hx r
  rw [Agree,law_dilate hr,map_zero,sub_zero,xpow_cancel (by rw [eval_C]; exact hr)] at hy
  exact hy

theorem Reduced.scale (h : Reduced k s u a b c f g φ) (hr : r ≠ 0) :
    Reduced k (s*r) (u*r) (a*r^3) (b*r^3) (c*r^3) f g φ := by
  refine ⟨h.toRoot,?_,?_⟩
  · simpa [hr] using h.nonzero
  change X^(2*k+2) ∣ law k _ _ _ _ _ φ
  rw [law_scale]
  exact dvd_mul_of_dvd_right (show X^(2*k+2) ∣ law k s u a b c φ from h.action) _

variable [CharP K p]

def Regular (k : ℕ) (s a : K) : Prop :=
  ∃ (u b c : K) (f g φ : Polynomial K), Reduced k s u a b c f g φ ∧ φ.coeff (k+1) ≠ 0

def Exceptional (K : Type*) [Field K] (k i : ℕ) : Prop :=
  ∃ (u c : K) (f g φ : Polynomial K),
    Reduced k 1 u 0 (((k:K)-i)*(2*k-i)) c f g φ ∧ φ.coeff i ≠ 0

theorem Reduced.regular (h : Reduced k s u a b c f g φ) (hk : 3 ≤ k) (hp : 12*k < p)
    (ha : a ≠ 0) (hd : d ≠ 0) : Regular k s d := by
  have hh := h.dilate (div_ne_zero ha hd)
  rw [show a/(a/d) = d by field_simp] at hh
  exact ⟨_,_,_,_,_,_,hh,hh.next (by omega) hp hd⟩

theorem Reduced.cases (h : Reduced k s u a b c f g φ) (hk : 3 ≤ k) (hp : 12*k < p)
    (hd : d ≠ 0) :
    Regular k 0 d ∨ Regular k 1 d ∨ ∃ i, k < i ∧ i < 2*k ∧ Exceptional K k i := by
  by_cases ha : a = 0
  · subst a
    have hs := h.resonance_ne hk hp
    have hh := h.scale (inv_ne_zero hs)
    rw [mul_inv_cancel₀ hs,zero_mul] at hh
    obtain ⟨i,hi,ht,hn,he⟩ := hh.resonance (by omega) hp
    rw [he,one_pow,mul_one] at hh
    exact .inr (.inr ⟨i,hi,ht,_,_,_,_,_,hh,hn⟩)
  by_cases hs : s = 0
  · subst s; exact .inl (h.regular hk hp ha hd)
  have hh := h.scale (inv_ne_zero hs)
  rw [mul_inv_cancel₀ hs] at hh
  exact .inr (.inl (hh.regular hk hp (mul_ne_zero ha (pow_ne_zero _ (inv_ne_zero hs))) hd))

end J2.IntegralAxis
