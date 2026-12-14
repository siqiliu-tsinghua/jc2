module

public import J2.TwoForty.Eleven.Linear
public import J2.Eleven.Quotient

/-! # Three free entries determine the linear system in characteristic 19 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

variable {K : Type*} [Field K] [CharP K 19] {f : Seq K} {p q : Params K}

def Short {R : Type*} [CommRing R] (p : Params R) : Prop := ∀ i, 13 < i → p.main i = 0

omit [CharP K 19] in
theorem Short.combine_ok (hp : Short p) (hq : Short q) (a b : K) :
    Short (combine a b p q) := by
  intro i hi
  simp [combine,hp _ hi,hq _ hi]

theorem Conditions.null (hp : Conditions f p) (hf : f 0 = 1)
    (hh : p.main 13 = 0) (hs : p.s = 0) :
    (∀ i, i ≤ 13 → p.main i = 0) ∧ p.v = 0 := by
  have hu (i : ℕ) (hi : i ≤ 12) : (39:K)-3*(i:K) ≠ 0 := by
    have hz := Eleven.small_cast (K := K) (13-i) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at hz
    push_cast at hz
    rw [show (39:K)-3*i = 3*(13-i) by ring]
    exact mul_ne_zero (by exact_mod_cast Eleven.small_cast (K := K) 3 (by decide) (by decide)) hz
  have h (i : ℕ) (hi : i ≤ 13) : p.main i = 0 := by
    suffices ∀ j : ℕ, 13-i = j → p.main i = 0 from this _ rfl
    intro j hj
    induction j using Nat.strong_induction_on generalizing i with
    | h l ih =>
      by_cases he : i = 13
      · exact he ▸ hh
      have hz : high f p i = 0 := by
        by_cases h₀ : i = 0
        · subst i
          have ht := hp.two
          rw [rowTwo,hs,mul_zero,zero_add,mul_zero] at ht
          simpa [upper,high,show (13:K)*3 = 39 by ring,show (5:K)+3 = 8 by ring] using ht
        exact hp.above i (by omega) (by omega)
      rw [high,Finset.sum_eq_single i] at hz
      · rw [ite_eq_left le_rfl,Nat.sub_self,hf,mul_one,
          show (39:K)+5*i-8*i = 39-3*i by ring] at hz
        exact (mul_eq_zero.mp hz).resolve_left (hu i (by omega))
      · intro m hm hn
        have := Finset.mem_range.mp hm
        split
        · rw [ih (13-m) (by omega) m (by omega) rfl,mul_zero]
        rfl
      · simp [show i < 14 by omega]
  refine ⟨h,?_⟩
  have hw := hp.three
  rw [rowThree,hp.two,hs,hf] at hw
  norm_num [step,-mul_eq_zero] at hw
  have hv : (150:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,← Nat.cast_zero (R := K),Ne,CharP.natCast_eq_natCast _ 19]
    decide
  apply (mul_eq_zero.mp _).resolve_left hv
  linear_combination hw

theorem Conditions.unique (hp : Conditions f p) (hq : Conditions f q)
    (h₁ : Short p) (h₂ : Short q) (hf : f 0 = 1)
    (hh : p.main 13 = q.main 13) (hu : p.u = q.u) (hs : p.s = q.s) : p = q := by
  obtain ⟨h,hv⟩ := (hp.combine_ok hq 1 (-1)).null hf (by simp [combine,hh]) (by simp [combine,hs])
  have h₃ : p.main = q.main := by
    ext i
    rcases le_or_gt i 13 with hi|hi
    · simpa [combine,← sub_eq_add_neg,sub_eq_zero] using h i hi
    simp [h₁ i hi,h₂ i hi]
  have h₄ : p.v = q.v := by simpa [combine,← sub_eq_add_neg,sub_eq_zero] using hv
  cases p; cases q; congr

end J2.TwoForty.AtEleven
