module

public import J2.TwentyFour396.Limit
public import J2.TwentyFour396.SevenNonzero

/-! # Reading the two normalizations of the sevenfold plate -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Check Polynomial
variable {K : Type*} [Field K] {F G Y : K[X]}

namespace Seven

def point (F : K[X]) : ℕ → K
  | 3 => F.coeff 2
  | 5 => F.coeff 3
  | 7 => F.coeff 4
  | 11 => F.coeff 5
  | 13 => F.coeff 6
  | 17 => F.coeff 7
  | _ => 0

theorem value_label (h : Plate F G Y) {a : ℕ} (ha : value (point F) a = F.coeff 1)
    (j : ℕ) : value (point F) (label a j) = F.coeff j := by
  match j with
  | 0 => rw [label,value_one,h.base.f0]
  | 1 => exact ha
  | 2 | 3 | 4 | 5 | 6 | 7 => rw [label,value_prime _ (by decide)]; rfl
  | j+8 =>
    rw [coeff_eq_zero_of_natDegree_lt (by rw [h.df]; omega)]
    rfl

theorem top (h : Plate F G Y) : value (point F) 17 ≠ 0 := by
  rw [value_prime _ (by decide)]
  change F.coeff 7 ≠ 0
  rw [← h.df,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (fun e => by have := h.df; rw [e,natDegree_zero] at this; contradiction)

variable [CharP K 43]

theorem gaps_zero (h : Plate F G Y) {a : ℕ} (ha : value (point F) a = F.coeff 1)
    {t : ℕ → Check.Sum} (h₀ : t 0 = [(1,1)]) (ht : jetTest 43 4 3 16 (label a) t = true) :
    Zeroes (point F) (gaps t) := by
  have hg (i : ℕ) (hi : 9 < i) (hi' : i < 16) : Check.eval (point F) (t i) = 0 :=
    (eval_jet h.base (by decide) (by decide) (by decide) (value_label h ha)
      h₀ ht i hi').trans (coeff_eq_zero_of_natDegree_lt (by rw [h.dg]; exact hi))
  intro q hq
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hg _ (by decide) (by decide)

theorem one (h : Plate F G Y) (h₁ : F.coeff 1 = 1) : Zeroes (point F) (gaps atOne) :=
  gaps_zero h ((value_one _).trans h₁.symm) rfl atOne_jet

theorem root (h : Plate F G Y) (h₁ : F.coeff 1 = 1) (i : ℕ) (hi : i < 6) :
    Check.eval (point F) (atRoot i) = Y.coeff i :=
  eval_jet h.root (by decide) (by decide) (by decide)
    (value_label h ((value_one _).trans h₁.symm)) rfl atRoot_jet i hi

end Seven

theorem Plate.first [CharP K 43] (h : Plate F G Y) : F.coeff 1 ≠ 0 := by
  intro h₁
  exact Seven.nonzero (Seven.top h)
    (Seven.gaps_zero h (a:=0) (by rw [h₁]; rfl) rfl Seven.atZero_jet)

end J2.TwentyFour396
