module

public import J2.ThreeNinetyOne.Eleven.ColumnLimit
public import J2.ThreeNinetyOne.Eleven.CentralSeven

/-! # The scaled central rows and their integer certificates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def centralY (i j : ℕ) : ℕ :=
  (([[0,6,1,4],[4,5,3,4],[0,0,2,0],[3,0,6,3],[1,6,0,3]][i]?.getD [])[j]?).getD 0

def centralZ (i : ℕ) : ℕ := [6,6,0,2,2][i]?.getD 0

def modulus (i : ℕ) : ℤ := if i < 3 then 1 else 7

def linearValue (f : ℕ → ℕ) (i j : ℕ) : ℤ :=
  let m := coeffs i j
  m.1*f (i+2)+m.2.1*f (i+1)+m.2.2*f i

def highFactor (i j : ℕ) : ℕ := 39+(i-j)-7*j
def highTerm (i j : ℕ) : ℕ := highFactor i j*(value 13447 (39+(i-j))/7)

def lastValue (i : ℕ) : ℕ :=
  total (fun j => value 1921 j*highTerm i j) (i+1)

def centralTest (d x : ℤ) (y : ℕ) := (d*7 ∣ x-d*y)

instance (d x : ℤ) (y : ℕ) : Decidable (centralTest d x y) := by
  unfold centralTest; infer_instance

set_option maxHeartbeats 1800000 in
theorem central_front :
    ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.range 4,
      centralTest (modulus i*modulus j) (linearValue (value 1921) i j) (centralY i j) ∧
      (modulus i*modulus j ∣ 7*linearValue (leftCoeff 1921) i j) ∧
      (modulus i*modulus j ∣ 7*linearValue (rightCoeff 1921) i j) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem central_last :
    ∀ i ∈ Finset.range 5,
      centralTest (modulus i*7) (lastValue i) (centralZ i) ∧
      ∀ j ∈ Finset.range (i+1), 7 ∣ highTerm i j ∧
        7 ∣ value 13447 (39+(i-j)) ∧
        49 ∣ leftCoeff 13447 (39+(i-j)) ∧ 49 ∣ rightCoeff 13447 (39+(i-j)) := by
  decide +kernel

theorem central_rank [CharP K 7] :
    ¬system 5 (fun i j => (centralY i j:K)) (fun i => (centralZ i:K)) := by
  rintro ⟨x,y,z,d,e,ha,h⟩
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  norm_num [centralY,centralZ,List.getElem?_cons] at h₀ h₁ h₂ h₃ h₄
  replace h₂ := mul_eq_zero.mpr h₂
  have h₇ : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  rcases ha with hx|hy|hz|hd|he
  · apply hx
    linear_combination h₀ - h₁ - 3*h₂ - h₃ + h₄ + (x-y+2*z)*h₇
  · apply hy
    linear_combination -2*h₀ + 2*h₁ + 3*h₂ + 3*h₃ - 3*h₄ - (2*x-3*y+4*z)*h₇
  · apply hz
    linear_combination -3*h₂ + z*h₇
  · apply hd
    linear_combination -3*h₀ + h₂ - h₃ + 3*h₄ + (z+d+2*e)*h₇
  · apply he
    linear_combination 3*h₀ - 2*h₁ - 2*h₂ + h₄ + (x-2*y+z-d-e)*h₇

end DoublePlus

end J2.ThreeNinetyOne.Eleven
