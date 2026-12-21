module

public import J2.ThreeNinetyOne.Eleven.ShortLinear

/-! # Products with specified coefficients divisible by the velocity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

/-- Up to the truncation order, retain integrality everywhere and
divisibility by the velocity on a prescribed set of indices. -/
structure CoeffBound (O : ValuationSubring K) (v : K) (p : ℕ → Prop) (f : K[X]) : Prop where
  integral : ∀ i < 49, f.coeff i ∈ O
  div : ∀ i < 49, p i → v⁻¹*f.coeff i ∈ O

def offSeven (i : ℕ) : Prop := ¬7 ∣ i

def afterSeven (i : ℕ) : Prop := i%7 = 1

namespace CoeffBound

variable {p₁ p₂ p₃ : ℕ → Prop}

theorem add (hf : CoeffBound O v p₁ f) (hg : CoeffBound O v p₁ g) :
    CoeffBound O v p₁ (f+g) := by
  constructor
  · intro i hi; rw [coeff_add]; exact add_mem (hf.integral i hi) (hg.integral i hi)
  intro i hi hp
  rw [coeff_add,mul_add]
  exact add_mem (hf.div i hi hp) (hg.div i hi hp)

theorem prod (hf : CoeffBound O v p₁ f) (hg : CoeffBound O v p₂ g)
    (hp : ∀ i j, p₃ (i+j) → p₁ i ∨ p₂ j) : CoeffBound O v p₃ (f*g) := by
  constructor
  · intro i hi
    rw [coeff_mul]
    apply sum_mem
    rintro ⟨j,k⟩ hk
    have he : j+k=i := Finset.mem_antidiagonal.mp hk
    exact mul_mem (hf.integral j (by omega)) (hg.integral k (by omega))
  intro i hi hh
  rw [coeff_mul,Finset.mul_sum]
  apply sum_mem
  rintro ⟨j,k⟩ hk
  have he : j+k=i := Finset.mem_antidiagonal.mp hk
  change v⁻¹*(f.coeff j*g.coeff k) ∈ O
  rcases hp j k (he.symm ▸ hh) with hx|hx
  · rw [← mul_assoc]
    exact mul_mem (hf.div _ (by omega) hx) (hg.integral k (by omega))
  rw [mul_left_comm]
  exact mul_mem (hf.integral j (by omega)) (hg.div _ (by omega) hx)

theorem mul (hf : CoeffBound O v offSeven f) (hg : CoeffBound O v offSeven g) :
    CoeffBound O v offSeven (f*g) :=
  hf.prod hg (by unfold offSeven; intros; omega)

theorem carry (hf : CoeffBound O v afterSeven f) (hg : CoeffBound O v offSeven g) :
    CoeffBound O v afterSeven (f*g) :=
  hf.prod hg (by unfold offSeven afterSeven; intros; omega)

theorem const (ha : a ∈ O) : CoeffBound O v offSeven (C a) := by
  constructor
  · intro i _
    rw [coeff_C]; split
    · exact ha
    exact O.zero_mem
  intro i _ hi
  rw [coeff_C_of_ne_zero (show i ≠ 0 from fun h => hi (h ▸ dvd_zero 7)),mul_zero]
  exact O.zero_mem

theorem pow (hf : CoeffBound O v offSeven f) (i : ℕ) : CoeffBound O v offSeven (f^i) := by
  induction i with
  | zero => rw [pow_zero,← map_one C]; exact const O.one_mem
  | succ i ih => rw [pow_succ]; exact ih.mul hf

theorem scale (hf : CoeffBound O v p₁ f) (ha : a ∈ O) :
    CoeffBound O v p₁ (C a*f) := by
  constructor
  · intro i hi
    rw [coeff_C_mul]
    exact mul_mem ha (hf.integral _ hi)
  intro i hi hh
  rw [coeff_C_mul,mul_left_comm]
  exact mul_mem ha (hf.div _ hi hh)

theorem convert_left (hf : CoeffBound O v p₁ f) (he : Agree 49 g f) :
    CoeffBound O v p₁ g := by
  constructor
  · intro i hi; rw [he.coeff hi]; exact hf.integral i hi
  intro i hi h; rw [he.coeff hi]; exact hf.div i hi h

end CoeffBound

end Short

end J2.ThreeNinetyOne.Eleven
