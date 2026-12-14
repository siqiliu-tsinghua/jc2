module

public import J2.Good.Horner
public import J2.TwoTwentyEight.Angular
public import J2.TwoTwentyEight.Place

/-! # The five sevenfold angle records at the split prime -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Check Good IsLocalRing OneSixtyEight.Seven

namespace Angular

structure Record where
  z : ℕ
  p1 : ℕ
  p2 : ℕ
  p7 : ℕ
  q10 : ℕ
  l6 : ℕ
  l7 : ℕ

def mark : Fin 5 → Record
  | 0 => ⟨2543,824,4573,867,3347,3068,1711⟩
  | 1 => ⟨2642,2438,2744,2054,911,78,3677⟩
  | 2 => ⟨3243,115,1670,3157,905,1928,444⟩
  | 3 => ⟨3771,72,596,2054,1495,3396,652⟩
  | _ => ⟨3797,4090,3088,1367,3406,3869,1678⟩

variable {K : Type*} [Field K] {A : ValuationSubring K} {σ : ℕ → K}

structure Read (A : ValuationSubring K) (σ : ℕ → K) (i : Fin 5) : Prop where
  z : Red A (value σ 257) (mark i).z
  p1 : Red A (value σ 71) (mark i).p1
  p2 : Red A (value σ 73) (mark i).p2
  p7 : Red A (value σ 101) (mark i).p7
  q10 : Red A (value σ 197) (mark i).q10
  l6 : Red A (value σ 269) (mark i).l6
  l7 : Red A (value σ 271) (mark i).l7

theorem split_root {x : K} [CharP (ResidueField A) 5189] (h : Horner.val x angleCoef = 0) :
    ∃ i : Fin 5, Red A x (mark i).z := by
  obtain ⟨y,hy,he⟩ := Horner.reduce_root (A := A) h (by
    norm_num [angleCoef,Horner.val]
    change (169:ResidueField A) ≠ 0
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]
    decide)
  have hp : (5189:ResidueField A) = 0 := CharP.cast_eq_zero _ 5189
  have hz : (y-2543)*(y-2642)*(y-3243)*(y-3771)*(y-3797) = 0 := by
    have hn : (169:ResidueField A) ≠ 0 := by
      rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5189]; decide
    apply mul_left_cancel₀ hn
    norm_num [angleCoef,Horner.val] at he
    linear_combination he +
      (-520*y^4+3310144*y^3-10440501382*y^2+16345022614635*y-10160762158594638)*hp
  simp only [mul_eq_zero,sub_eq_zero] at hz
  rcases hz with (((h|h)|h)|h)|h
  · exact ⟨0,by rw [h] at hy; exact hy⟩
  · exact ⟨1,by rw [h] at hy; exact hy⟩
  · exact ⟨2,by rw [h] at hy; exact hy⟩
  · exact ⟨3,by rw [h] at hy; exact hy⟩
  · exact ⟨4,by rw [h] at hy; exact hy⟩

theorem marks [CharZero K] (A : ValuationSubring K) [CharP (ResidueField A) 5189]
    (h : Frame σ) (he : value σ 257 = value σ 263) :
    ∃ i : Fin 5, Read A σ i := by
  have hs := saturated h he
  have ht := hs.identity angle_ok
  rw [Horner.encode_eval] at ht
  obtain ⟨i,hi⟩ := split_root (A := A) ht
  refine ⟨i,hi,?_,?_,?_,?_,?_,?_⟩
  · have h0 := hs.identity p1_ok
    rw [Horner.linear_eval] at h0
    exact Horner.solve ClockSystem.split_prime hi h0
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [4021632] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [4021632]*(mark j).p1+
        Horner.val ((mark j).z:ZMod 5189) p1Coef = 0) i)
  · have h1 := hs.identity p2_ok
    rw [Horner.linear_eval] at h1
    exact Horner.solve ClockSystem.split_prime hi h1
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [4021632] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [4021632]*(mark j).p2+
        Horner.val ((mark j).z:ZMod 5189) p2Coef = 0) i)
  · have h2 := hs.identity p7_ok
    rw [Horner.linear_eval] at h2
    exact Horner.solve ClockSystem.split_prime hi h2
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [377028] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [377028]*(mark j).p7+
        Horner.val ((mark j).z:ZMod 5189) p7Coef = 0) i)
  · have h3 := hs.identity q10_ok
    rw [Horner.linear_eval] at h3
    exact Horner.solve ClockSystem.split_prime hi h3
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [111712] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [111712]*(mark j).q10+
        Horner.val ((mark j).z:ZMod 5189) q10Coef = 0) i)
  · have h4 := hs.identity l6_ok
    rw [Horner.linear_eval] at h4
    exact Horner.solve ClockSystem.split_prime hi h4
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [754056] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [754056]*(mark j).l6+
        Horner.val ((mark j).z:ZMod 5189) l6Coef = 0) i)
  · have h5 := hs.identity l7_ok
    rw [Horner.linear_eval] at h5
    exact Horner.solve ClockSystem.split_prime hi h5
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [1508112] ≠ 0) i)
      ((by decide +kernel : ∀ j, Horner.val ((mark j).z:ZMod 5189) [1508112]*(mark j).l7+
        Horner.val ((mark j).z:ZMod 5189) l7Coef = 0) i)

end Angular

end J2.TwoTwentyEight
