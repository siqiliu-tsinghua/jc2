module

public import J2.DoubleSeven.Centered

/-! # Linear identities for computing polynomial moments at infinity -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight

namespace Functional

def applyAt (k i : ℕ) (F : K[X]) := rho k (X^i*F)

variable (k i : ℕ) (a : K) (P Q W : K[X])

theorem start : rho k P = applyAt k 0 (P*1) := by simp [applyAt]
theorem fin : applyAt k i (1:K[X]) = (mass k i : K) := by simp [applyAt,rho_power]
theorem step : applyAt k i (X*P) = applyAt k (i+1) P := by
  rw [applyAt,applyAt,pow_succ,mul_assoc]

theorem scale : applyAt k i (C a*P) = a*applyAt k i P := by
  rw [applyAt,mul_left_comm,rho_C,applyAt]

theorem inc : applyAt k i ((P+Q)*W) = applyAt k i (P*W)+applyAt k i (Q*W) := by
  simp only [applyAt,add_mul,mul_add,map_add]

theorem dec : applyAt k i ((P-Q)*W) = applyAt k i (P*W)-applyAt k i (Q*W) := by
  simp only [applyAt,sub_mul,mul_sub,map_sub]

theorem lower : applyAt (k+1) i (span K*P) = applyAt k i P := by
  rw [applyAt,mul_left_comm,add_comm]
  simpa [applyAt] using rho_shift (X^i*P) 1 k

theorem num (m : ℕ) [m.AtLeastTwo] :
    applyAt k i (ofNat(m)*P) = ofNat(m)*applyAt k i P := by
  rw [← map_ofNat (C : K →+* K[X]),scale]

end Functional

namespace Extra

def cubic (c u v w : K) :=
  let z := X+C c-1
  z^3+C u*z^2+C v*z+C w

def axisTerm (c : K) := X-C c
def middle (c d h : K) := axisTerm c*chord d h+C (c*(1-c))*span K
def block (c u v w : K) := axisTerm c*cubic c u v w
def delta (c : K) := X+C c-1

def quad (c d h R U l : K) :=
  middle c d h^2+axisTerm c^2*panel₂ R U l
where panel₂ (R U l : K) := chord R U+C l*span K

def third (c d h R U l S V q t : K) :=
  middle c d h^3+3*middle c d h*axisTerm c^2*quad.panel₂ R U l+
    axisTerm c^3*(chord S V+(C q+C t*X)*span K)

end Extra

end J2.DoubleSeven
