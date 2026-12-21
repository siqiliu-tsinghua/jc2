module

public import J2.ThreeNinetyOne.Eleven.SepticBlockSix

/-! # Projection of both residual systems onto six free coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.LinearMod
namespace Block
variable {x y : ℕ → K} {M N : ℕ → ℕ}

theorem same (h : M i = N i) (x : ℕ → K) :
    action 61 (packed M) x i = action 61 (packed N) x i := by
  simp only [action,packed,h]

theorem unit (h : M i = 16^j) (x : ℕ → K) (hj : j < 61) :
    action 61 (packed M) x i = x j := by
  rw [action,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hj)]
  · simp [packed,h,Nat.div_self (by positivity : 0 < 16^j)]
  intro t _ hne
  simp only [packed,h]
  rcases hne.lt_or_gt with ht|ht
  · have hh : 16^j/16^t%16 = 0 := by
      rw [Nat.pow_div ht.le (by decide : 0 < 16)]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    rw [hh,Nat.cast_zero,Int.cast_zero,zero_mul]
  rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 16) ht)]
  simp

theorem zeroes (hc : Common x) (i : ℕ) (hi : i < 55) :
    action 61 (packed original) x i = 0 := by
  have he : chosen i < 70 ∧ original i = bank (chosen i) := included ⟨i,hi⟩
  have ht : action 61 (packed original) x i = action 61 (packed bank) x (chosen i) := by
    simp only [action,packed,he.2]
  rw [ht]
  by_cases ha : chosen i < 68
  · rw [same (show bank (chosen i) = matrix (chosen i) by rw [bank,ite_eq_left ha])]
    exact hc.1 _ ha
  have : chosen i = 68 ∨ chosen i = 69 := by omega
  rcases this with h|h
  · rw [h,unit (show bank 68 = 16^4 from rfl) x (by decide),hc.2.1]
  rw [h,unit (show bank 69 = 16^6 from rfl) x (by decide),hc.2.2]

def short (w : ℕ → K) := action 6 (packed values) w

theorem project [CharP K 7] (hc : Common x) (hn : ∃ i < 61, x i ≠ 0) :
    ∃ y : ℕ → K, (∃ i < 6, y i ≠ 0) ∧
      (∀ i < 104, image x i = short y i) ∧ x 5 = short y 104 := by
  obtain ⟨y,hy,hx⟩ := Cut.coordinates (k:=55) (m:=6) (a:=inverse) (b:=original)
    (fun i => leftInverse i) observations (zeroes hc) hn
  refine ⟨y,hy,?_,?_⟩
  · intro i hi
    unfold image
    rw [← same (show observe i = matrix i by rw [observe,ite_eq_left hi])]
    exact hx i (by omega)
  rw [← unit (show observe 104 = 16^5 from rfl) x (by decide)]
  exact hx 104 (by decide)

theorem reduced (h₁ : ∀ i < 104, image x i = short y i) (h₂ : x 5 = short y 104)
    (ha : Integral x a) (i : ℕ) (hi : i < 15) :
    short y (74+i) + (fifth i:K)*short y 104 + (link i:K)*short y (58+(i+1))
      - a*short y (89+i) = 0 := by
  simpa only [h₁ (74+i) (by omega),h₁ (58+(i+1)) (by omega),
    h₁ (89+i) (by omega),h₂] using ha i hi

theorem reducedPole (h₁ : ∀ i < 104, image x i = short y i) (h₂ : x 5 = short y 104)
    (ha : Polar x) (i : ℕ) (hi : i < 15) :
    short y (89+i) - ((extra i:K)+(link i:K)*(shift (i+1):K))*short y 104 = 0 := by
  simpa only [h₁ (89+i) (by omega),h₂] using ha i hi

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
