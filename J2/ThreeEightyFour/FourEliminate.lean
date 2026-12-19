module

public import J2.ThreeEightyFour.FourScalar

/-! # Elimination in the quartic parameter at the three late odd indices -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n : ℕ}
    {p t k m u r : K} {A B U' V' : K[X]}

variable [CharZero K]

def quad (b : K) := 27*b^2-9*b+1

omit [CharZero K] in
theorem Config.quartic (h : Config p t a b) :
    -39366*b^4+26244*b^3-9477*b^2+1620*b-108 = 0 := by
  apply mul_left_cancel₀ h.nz
  linear_combination -36*(27*b^2-9*b+1)*h.circle + 9*(9*b-2)^2*h.cross +
    324*(27*b^2-9*b+1)*(a+(9*b-2)*(a-p))*h.line

theorem Config.difference (h : Config p t a b) : a-p ≠ 0 := by
  intro he
  have hp := h.line
  rw [he,mul_zero] at hp
  have ha := sub_eq_zero.mp he
  subst a p
  have hb : b = 1/9 := by
    apply mul_left_cancel₀ h.nz
    linear_combination h.circle/18
  apply h.nz
  subst b
  linear_combination -3*h.cross/5

theorem Config.short (h : Config p t a b) : p*(6*b-1)+a ≠ 0 := by
  intro he
  have hg : 6*b*(9*b-3)+1 = 0 := by
    apply mul_left_cancel₀ h.difference
    linear_combination he-6*b*h.line
  have hh : (117:K) = 0 := by
    linear_combination (6*b-4)*h.quartic + (4374*b^3-4374*b^2+1458*b-315)*hg
  norm_num at hh

theorem Config.late (h : Config p t a b) (hn : n = 9 ∨ n = 11) :
    (46-n:K)*(6*b-1)+(64-n:K)*quad b ≠ 0 := by
  intro he
  unfold quad at he
  rcases hn with rfl|rfl
  · have hh : (1727494344:K) = 0 := by
      push_cast at he
      linear_combination (85795933-1151356635*b)*h.quartic +
        (-30521417706*b^3+17010975888*b^2-5366769939*b+610747506)*he
    norm_num at hh
  have hh : (1429397496:K) = 0 := by
    push_cast at he
    linear_combination (75239185-958311603*b)*h.quartic +
      (-26362609758*b^3+14726050776*b^2-4647179385*b+530846082)*he
  norm_num at hh

theorem late_zero (hc : Config p t a b) (hn : n = 9 ∨ n = 11)
    (hs : Scalar p t a b k m w u n) (hr : Response A B U' V' n r k m w u) :
    w = 0 ∧ u = 0 ∧ m = 0 := by
  have h₃ : (46-n:K)*w*(a-p)+18*u = 0 := by
    linear_combination 9*hs.three (by omega) + (a-p)*hr.high
  have hd : a+3*b*p-p = (a-p)*quad b := by
    unfold quad; linear_combination 3*b*hc.line
  have h₄ : -(64-n:K)*w*((a-p)*quad b)+18*u*(6*b-1) = 0 := by
    rw [← hd]
    linear_combination 9*hs.four (by omega) - (a+3*b*p-p)*hr.high
  have hw : w = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hc.difference (hc.late hn))
    linear_combination (6*b-1)*h₃-h₄
  have hu : u = 0 := by
    rw [hw] at h₃
    linear_combination h₃/18
  have h₁ := hs.one
  have h₂ := hs.two (by omega)
  subst w u
  refine ⟨rfl,rfl,?_⟩
  apply mul_left_cancel₀ hc.short
  linear_combination ((6*b-1)*h₁+h₂)/3

theorem early_zero (hc : Config p t a b) (hn : n ≤ 7)
    (hs : Scalar p t a b k m w u n) (hr : Response A B U' V' n 0 k m w u) :
    w = 0 ∧ u = 0 ∧ m = 0 := by
  have hm : m = 0 := by
    rcases hn.eq_or_lt with he|hl
    · subst n
      have ht := hr.low
      push_cast at ht
      apply mul_left_cancel₀ hc.short
      linear_combination (6*b-1)*hs.one - hs.two (by decide) +
        (12*a-6*p*(6*b-1))*ht/21
    exact hr.early hl
  have hu : u = 0 := by
    have ht := hr.low
    rw [hm,mul_zero,sub_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr
      (by exact_mod_cast (by omega : 28 ≠ n)))
  have h₁ := hs.one
  subst m u
  refine ⟨?_,rfl,rfl⟩
  apply mul_left_cancel₀ hc.nz
  linear_combination h₁/2

theorem extinguish (hc : Config p t a b)
    (hn : n%2 = 1) (hl : n ≤ 11) (he : n ≤ 7 → r = 0)
    (hs : Scalar p t a b k m w u n) (hr : Response A B U' V' n r k m w u) :
    U' = 0 ∧ V' = 0 ∧ r = 0 := by
  have ht : w = 0 ∧ u = 0 ∧ m = 0 := by
    by_cases hh : n ≤ 7
    · exact early_zero hc hh hs ((he hh) ▸ hr)
    exact late_zero hc (by omega) hs hr
  obtain ⟨rfl,rfl,rfl⟩ := ht
  have hk : k = 0 := by linear_combination hr.high/9
  subst k
  have hd := hr.first
  have hv := hr.second
  have hx := pow_ne_zero 3 (X_ne_zero (R := K))
  refine ⟨?_,?_,by linear_combination -hr.low⟩
  · apply mul_left_cancel₀ hx
    simpa [Flow,pulse,rate] using hd
  apply mul_left_cancel₀ hx
  simpa [Flow,pulse,rate] using hv

end J2.ThreeEightyFour.FourOrbit
