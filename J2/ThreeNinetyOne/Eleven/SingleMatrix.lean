module

public import J2.ThreeNinetyOne.Eleven.SingleAffine

/-! # Linear equations at a root of the residual quadratic -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.LinearMod

/-- The two coefficients of the left product after replacing Z² by Z+3.
The matrix entries are given by their values at 0 and 1. -/
def constPart (n : ℕ) (A B M N : Table) : Table :=
  fun i j => product n A M i j + 3*product n B (N-M) i j

def linearPart (n : ℕ) (A B M N : Table) : Table :=
  fun i j => product n A (N-M) i j + product n B N i j

variable {s : ℕ → K} {M N A' B' : Table}

theorem action_diff (n : ℕ) (M N : Table) (s : ℕ → K) (i : ℕ) :
    action n (N-M) s i = action n N s i - action n M s i := by
  simp only [action,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem action_interpolate (n : ℕ) (A B M N : Table) (s : ℕ → K) (z : K) (i : ℕ) :
    action n (constPart n A B M N) s i + z*action n (linearPart n A B M N) s i =
    action n A (fun j => action n M s j + z*action n (N-M) s j) i +
      action n B (fun j => 3*action n (N-M) s j + z*action n N s j) i := by
  have h₀ : action n (constPart n A B M N) s i =
      action n A (action n M s) i + 3*action n B (action n (N-M) s) i := by
    rw [action_comp,action_comp]
    simp only [action,constPart,Int.cast_add,Int.cast_mul,Int.cast_ofNat,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  have h₁ : action n (linearPart n A B M N) s i =
      action n A (action n (N-M) s) i + action n B (action n N s) i := by
    rw [action_comp,action_comp]
    simp only [action,linearPart,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [h₀,h₁]
  simp only [action,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem injective_pair [CharP K 7] (hz : 3+z-z^2 = 0)
    (ha : ∀ i j : Fin n, (constPart n A' B' M N i j - identity i j) % 7 = 0)
    (hb : ∀ i j : Fin n, linearPart n A' B' M N i j % 7 = 0)
    (he : ∀ i < n, action n M s i + z*(action n N s i-action n M s i) = 0) :
    ∀ i < n, s i = 0 := by
  intro i hi
  have hm (j : ℕ) (hj : j < n) : action n M s j + z*action n (N-M) s j = 0 := by
    rw [action_diff,he _ hj]
  have hn (j : ℕ) (hj : j < n) : 3*action n (N-M) s j + z*action n N s j = 0 := by
    rw [action_diff]
    linear_combination z*he j hj + (action n N s j - action n M s j)*hz
  have hc : ∀ i j : Fin n, (linearPart n A' B' M N i j - (0:Table) i j) % 7 = 0 := by
    simpa using hb
  have hv := action_interpolate n A' B' M N s z i
  rw [Check.LinearMod.change ha hi,Check.LinearMod.change hc hi] at hv
  have vanish {g : ℕ → K} (h : ∀ j < n, g j = 0) (T : Table) :
      action n T g i = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [h j (Finset.mem_range.mp hj),mul_zero]
  rw [vanish hm,vanish hn] at hv
  simpa [action,identity,hi] using hv

end Single

end J2.ThreeNinetyOne.Eleven
