module

public import J2.TwoForty.Twins.Interpolate

/-! # The two integral fivefold clusters and the half-integral alternative -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V A B H T D G M N : Plane K} {f g F S E : Polynomial K}
    {α β J z δ w ε : K} {a b d e r k : ℕ}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem Left.others (u : Left A B f J) (hz : f.rootMultiplicity z = 3)
    (w : K) (hw : w ≠ z) : f.rootMultiplicity w ≤ 1 := by
  by_cases he : w = 0
  · rw [he,u.zero]
  have hn : z ≠ 0 := by intro hh; rw [hh,u.zero] at hz; contradiction
  have := three_orders u.side.monic.ne_zero he hw hn.symm
  rw [u.side.degree,u.zero,hz] at this
  omega

theorem Triple.linear_zero (h : Triple P Q f J z δ T)
    (hs : ∀ w, w ≠ z → f.rootMultiplicity w ≤ 1)
    (hg : Adapted G z δ 1 0) (hv : Twin.Moment P Q G k ε) (hk : k ≤ 7) : ε = 0 := by
  exact h.zero hs hg (d := 1) (i := k) (by simpa using hv) (by omega) (by decide) (by omega)

omit [CharZero K] [IsAlgClosed K] in
theorem bound_one : Bound (dir 1 3) (1 : Plane K) (↑(0*3:ℕ)) := by
  simpa using bound_C (dir 1 3) (1:K)

namespace Frame
variable (h : Frame P Q A B f F α J)
include h

theorem half (hz : f.rootMultiplicity z = 3) (u : Right P Q U V g S β J 9 2 15 9 2) :
    False := by
  obtain ⟨v,h₁,h₂⟩ := h.compare u (bound_one (K := K)) (i := 36) (by decide)
    (L := 1) (W := 1) (m := 0) (n := 0) (by simp) (by simp)
    (j := 6) (l := 18) rfl rfl (by decide) (by decide) (by decide)
  exact h.left.side.occurs hz h₁ (u.side.half u.cap h₂ (by decide))

variable (u : Right P Q U V g S β J 5 1 5 4 3)
    (x₁ : Triple (child 5 1 10 A) (child 5 1 15 B) f J z δ T)
    (x₂ : Triple (child 5 1 10 U) (-(child 5 1 15 V)) g (-J) w ε D)
include u x₁ x₂

theorem adjust (q : Fit G (liftRoot 0 α F z δ) (liftRoot (-1) β S w ε) E)
    (hM : read 5 1 0 α F G = x K^5*M) (hm : Adapted M z δ 1 0) :
    ∃ N t, read 5 1 (-1) β S G = x K^5*N ∧ Adapted N w ε (-1) t := by
  have hs := h.left.others x₁.root
  obtain ⟨p,hp⟩ := q.error
  obtain ⟨W,hW,hb⟩ := q.right_early (by simp) (by decide : 0 < 5) (by decide : 0 < 1)
    (by decide) hp (β := β) (S := S) (by rw [read_liftRoot]; exact dvd_mul_right _ _)
  obtain ⟨v,h₁,h₂⟩ := h.compare u (p := 2) q.bound (i := 40) (by decide) hM hW
    (j := 5) (l := 6) rfl rfl (by decide) (by decide) (by decide)
  have hh := x₂.coefficient ((x₁.linear_zero hs hm h₁ (by decide)) ▸ h₂)
  rw [hb,Polynomial.eval_C,neg_eq_zero] at hh
  obtain ⟨p',hp'⟩ := step hp hh
  obtain ⟨W',hW',hb'⟩ := q.right_five (by simp) hp'
  obtain ⟨v',h₃,h₄⟩ := h.compare u (p := 2) q.bound (i := 41) (by decide) hM hW'
    (j := 6) (l := 6) rfl rfl (by decide) (by decide) (by decide)
  have hh' := x₂.coefficient ((x₁.linear_zero hs hm h₃ (by decide)) ▸ h₄)
  rw [hb',neg_eq_zero] at hh'
  exact q.right_six (by simp) (step hp' hh')

theorem balance {v : K} (ha : 196*v^7*amplitude f 3 z^3 = 3*(2*J)^2)
    (hb : 196*v^7*amplitude g 3 w^3 = 3*(2*(-J))^2) : False := by
  obtain ⟨G,E,q⟩ := interpolate (liftRoot 0 α F z δ) (liftRoot (-1) β S w ε)
  obtain ⟨M,hM,hm⟩ := q.left (by simp)
  obtain ⟨N,t,hN,hn⟩ := h.adjust u x₁ x₂ q hM hm
  have hs := h.left.others x₁.root
  have h₁ : read 5 1 0 α F (G^2) = x K^10*M^2 := by rw [map_pow,hM,mul_pow,← pow_mul]
  have h₂ : read 5 1 (-1) β S (G^2) = x K^10*N^2 := by rw [map_pow,hN,mul_pow,← pow_mul]
  obtain ⟨_,e₁,e₂⟩ := h.compare u (p := 4) (q.bound.pow 2) (i := 47) (by decide) h₁ h₂
    (j := 7) (l := 7) rfl rfl (by decide) (by decide) (by decide)
  have hs' := x₂.no_double hn (by simp) ((x₁.zero hs hm e₁ (by decide) (by decide) (by decide)) ▸ e₂)
  obtain ⟨_,e₃,e₄⟩ := h.compare u (p := 2) q.bound (i := 42) (by decide) hM hN
    (j := 7) (l := 7) rfl rfl (by decide) (by decide) (by decide)
  have ht := x₂.seven hs' hn (by simp) ((x₁.linear_zero hs hm e₃ (by decide)) ▸ e₄)
  subst t
  obtain ⟨_,e₅,e₆⟩ := h.compare u (p := 4) (q.bound.pow 2) (i := 49) (by decide) h₁ h₂
    (j := 9) (l := 9) rfl rfl (by decide) (by decide) (by decide)
  exact incompatible h.mothers.jn ha hb (x₁.nine hs hm (by simp) e₅)
    (x₂.nine hs' hn (by simp) e₆)

omit x₁ x₂ in
theorem integral (hz : f.rootMultiplicity z = 3) : False := by
  obtain ⟨v,h₁,h₂⟩ := h.compare u (bound_one (K := K)) (i := 36) (by decide)
    (L := 1) (W := 1) (m := 0) (n := 0) (by simp) (by simp)
    (j := 6) (l := 6) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨w,hw⟩ := u.side.witness u.cap h₂ (h.left.side.occurs hz h₁)
  have hr : Side (child 5 1 10 U) (-(child 5 1 15 V)) g (-J) 5 4 := by simpa using u.side
  obtain ⟨_,_,h₃⟩ := fix_triple h.left.side hz
  obtain ⟨_,_,h₄⟩ := fix_triple hr hw
  exact h.balance u h₃ h₄ (h.left.side.law hz h₁) (hr.law hw h₂)

end Frame

end J2.TwoForty.Twins
