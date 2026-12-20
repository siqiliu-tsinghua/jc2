module

public import J2.Fourteen392.Transport
public import J2.SevenPairs.Near

/-! # The normalized eleven sites in characteristic 29 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {x' y' : K → O}

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {v : ι → K} {α β κ r z : K} {e : ι}

open SevenPairs

def eleven (K : Type*) [Field K] : K[X] :=
  X^11+20*X^9+16*X^7+9*X^5+2*X^3+18*X

theorem eleven_cross : cross (eleven K) (X^2+1) = C 54 := by
  have hp : (29:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (K[X]) 29
  simp only [cross,eleven,derivative_mul,map_add,derivative_pow,derivative_X,
    derivative_ofNat,derivative_one,map_ofNat,Nat.cast_ofNat,Nat.reduceSub]
  linear_combination (X^12+17*X^10+28*X^8+15*X^6+5*X^4)*hp

theorem eleven_unique (hm : f.Monic) (hd : f.natDegree = 11)
    (hc : cross f (X^2+1) = C κ) : f = eleven K := by
  have hle : (f-eleven K).natDegree ≤ 10 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [eleven,coeff_sub,coeff_add,coeff_X_pow,coeff_ofNat_mul,coeff_X]
    rcases eq_or_lt_of_le (by omega : 11 ≤ i) with rfl|hu
    · have ht := hm.coeff_natDegree
      rw [hd] at ht
      norm_num [ht]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    simp [show i ≠ 11 by omega,show i ≠ 9 by omega,show i ≠ 7 by omega,show i ≠ 5 by omega,
      show i ≠ 3 by omega,show 1 ≠ i by omega]
  by_contra hh
  let p := f-eleven K
  have he : cross p (C 1*X^2+C 0*X+C 1) = C (κ-54) := by
    have h₀ := eleven_cross (K := K)
    rw [map_sub]
    simp only [p,cross,map_sub,map_one,map_zero,one_mul,zero_mul,add_zero] at hc h₀ ⊢
    linear_combination hc-h₀
  have hr := cross_row he p.natDegree
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+2),
    coeff_natDegree,mul_zero,mul_zero,add_zero,add_zero,mul_one] at hr
  have hu := (mul_eq_zero.mp hr).resolve_right (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hh))
  have hv : (↑(3*p.natDegree:ℕ):K) = ↑(4:ℕ) := by push_cast; exact sub_eq_zero.mp hu
  have ht := (CharP.natCast_eq_natCast K 29).mp hv
  change p.natDegree ≤ 10 at hle
  interval_cases p.natDegree <;> exact absurd ht (by decide)


end J2.Fourteen392
