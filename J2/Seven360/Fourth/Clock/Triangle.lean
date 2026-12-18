module

public import J2.Seven360.Fourth.Clock.Operator

/-! # Determination of the auxiliary layers -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Clock

open Check Check.Packed

variable {K : Type*} [Field K] {t u v : K} {n w : ℕ}


variable [CharP K 5189] {m f g : Layers K}

omit [CharP K 5189] in
theorem lower_eq {k : ℤ} {a b c : K × K} (hk : (k:K) ≠ 0) (ha : a.1 ≠ 0) (hb : a.2 ≠ 0)
    (h : layer k false a b = layer k false a c) : b = c := by
  simpa [layer,weights,form,hk,ha,hb,Prod.ext_iff] using h

theorem triangular (h₀ : (m 0).1 ≠ 0) (h₁ : (m 0).2 ≠ 0)
    (h : ∀ n, n < 4 → combine m f n = combine m g n) :
    ∀ n, n ≤ 6 → combine m f n = combine m g n := by
  have e0 : f 0 = g 0 := by
    have he := h 0 (by decide)
    simp only [combine,entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
    exact lower_eq (by
      rw [show factor (false,0,0) = 17 by decide,Int.cast_ofNat]
      exact_mod_cast (show (↑(17:ℕ) : K) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff K 5189];decide)) h₀ h₁ he
  have e1 : f 1 = g 1 := by
    have he := h 1 (by decide)
    simp only [combine,entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e0,
      add_right_inj,add_left_inj] at he
    exact lower_eq (by
      rw [show factor (false,0,1) = 13 by decide,Int.cast_ofNat]
      exact_mod_cast (show (↑(13:ℕ) : K) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff K 5189];decide)) h₀ h₁ he
  have e2 : f 2 = g 2 := by
    have he := h 2 (by decide)
    simp only [combine,entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e0,e1,
      add_right_inj,add_left_inj] at he
    exact lower_eq (by
      rw [show factor (false,0,2) = 9 by decide,Int.cast_ofNat]
      exact_mod_cast (show (↑(9:ℕ) : K) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff K 5189];decide)) h₀ h₁ he
  have e3 : f 3 = g 3 := by
    have he := h 3 (by decide)
    simp only [combine,entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,e0,e1,e2,
      add_right_inj,add_left_inj] at he
    exact lower_eq (by
      rw [show factor (false,0,3) = 5 by decide,Int.cast_ofNat]
      exact_mod_cast (show (↑(5:ℕ) : K) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff K 5189];decide)) h₀ h₁ he
  intro n hn
  interval_cases n <;> simp only [combine,entries,List.map_cons,List.map_nil,e0,e1,e2,e3]

end Clock

end Fourth

end J2.Seven360
