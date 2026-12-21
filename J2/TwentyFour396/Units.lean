module

public import J2.TwentyFour396.Variation

/-! # Three coefficients of the units in the sevenfold change of coordinates

The first unit is J = (1+ε)(1+bε). The fields u, v, w are the first
three coefficients of the logarithmic derivative ε D'/D for D = 1/d.
Only three polynomial identities are needed to normalize the source. -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

structure Units3 (K : Type*) where
  b : K
  u : K
  v : K
  w : K

namespace Units3
variable {K : Type*} [Field K]

def l1 (s : Units3 K) (m i : K) := m*(1+s.b)+i*s.u
def l2 (s : Units3 K) (m i : K) := -m*(1+s.b^2)+i*s.v
def l3 (s : Units3 K) (m i : K) := m*(1+s.b^3)+i*s.w

/-- First three coefficients of Jᵐ Dⁱ. -/
def e1 (s : Units3 K) (m i : K) := s.l1 m i
def e2 (s : Units3 K) (m i : K) := ((s.l1 m i)^2+s.l2 m i)/2
def e3 (s : Units3 K) (m i : K) :=
  ((s.l1 m i)^3+3*s.l1 m i*s.l2 m i+2*s.l3 m i)/6

def m1 (s : Units3 K) := -(1+s.b+3*s.u)/2
def m2 (s : Units3 K) := (1+s.b^2-3*s.v)/2
def m3 (s : Units3 K) := -(1+s.b^3+3*s.w)/2

def t1 (s : Units3 K) (k : K) := s.e1 7 k+s.m1
def t2 (s : Units3 K) (k : K) := s.e2 7 k+s.m1*s.e1 7 k+s.m2
def t3 (s : Units3 K) (k : K) :=
  s.e3 7 k+s.m1*s.e2 7 k+s.m2*s.e1 7 k+s.m3

structure Normal (s : Units3 K) : Prop where
  first : s.t1 16 = 1
  second : s.t2 16 = 0
  third : s.t3 16 = 0

/-- The coefficient of fᵢ gⱼ in the (a,b) term of the Jacobian. -/
def cell (a b i j : K) := (a-6)*(12-j)-(b-8)*(9-i)

variable [CharZero K]

theorem exists_normal (b : K) : ∃ s : Units3 K, s.b = b ∧ s.Normal := by
  let u := (2-13*(1+b))/29
  let r := 7*(1+b)+16*u
  let m := -(1+b+3*u)/2
  let v := (6*(1+b^2)-r^2-2*m*r)/13
  let t := -7*(1+b^2)+16*v
  let n := (1+b^2-3*v)/2
  let w := -(11*(1+b^3)+3*r*t+r^3+3*m*(t+r^2)+6*n*r)/23
  refine ⟨⟨b,u,v,w⟩,rfl,?_,?_,?_⟩
  · simp only [t1,e1,l1,m1,u]
    ring
  · simp only [t2,e2,e1,l2,l1,m1,m2]
    have he : 13*v = 6*(1+b^2)-r^2-2*m*r := by unfold v; ring
    unfold r m at he
    linear_combination he/2
  · simp only [t3,e3,e2,e1,l3,l2,l1,m1,m2,m3]
    have he : 23*w = -(11*(1+b^3)+3*r*t+r^3+3*m*(t+r^2)+6*n*r) := by unfold w; ring
    unfold t n r m at he
    linear_combination he/6

variable (s : Units3 K)

theorem product1 (i j : K) :
    cell 1 0 i j*s.e1 3 i + cell 0 1 i j*s.e1 4 j =
      s.t1 (i+j)*cell 0 0 i j := by
  unfold t1 e1 l1 m1 cell
  ring

theorem product2 (i j : K) :
    cell 2 0 i j*s.e2 3 i + cell 1 1 i j*s.e1 3 i*s.e1 4 j +
      cell 0 2 i j*s.e2 4 j = s.t2 (i+j)*cell 0 0 i j := by
  unfold t2 e2 e1 l2 l1 m2 m1 cell
  ring

set_option maxHeartbeats 1500000 in
theorem product3 (i j : K) :
    cell 3 0 i j*s.e3 3 i + cell 2 1 i j*s.e2 3 i*s.e1 4 j +
      cell 1 2 i j*s.e1 3 i*s.e2 4 j + cell 0 3 i j*s.e3 4 j =
        s.t3 (i+j)*cell 0 0 i j := by
  unfold t3 e3 e2 e1 l3 l2 l1 m3 m2 m1 cell
  ring

def cross (s : Units3 K) (i : K) := s.e1 7 i+3*s.m1

theorem product21 (i j : K) :
    cell 3 0 i j*(s.e1 3 i+2*s.m1) + cell 2 1 i j*s.e1 4 j =
      s.cross (i+j)*cell 2 0 i j := by
  unfold cross e1 l1 m1 cell
  ring

theorem product12 (i j : K) :
    cell 1 2 i j*s.e1 3 i + cell 0 3 i j*(s.e1 4 j+2*s.m1) =
      s.cross (i+j)*cell 0 2 i j := by
  unfold cross e1 l1 m1 cell
  ring

end Units3

variable {K : Type*} [Field K] {m : ℕ}

/-- Apply a scalar weight separately to each power of the terminal variable. -/
def weight (r : K → K) (f : K[X]) : K[X] :=
  ∑ i ∈ f.support, monomial i (r i*f.coeff i)

theorem weight_coeff (r : K → K) (f : K[X]) (i : ℕ) :
    (weight r f).coeff i = r i*f.coeff i := by
  rw [weight,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hi
    simp [notMem_support_iff.mp hi]

theorem weight_bound (r : K → K) {f : K[X]} (hf : f.natDegree ≤ m) :
    (weight r f).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [weight_coeff,coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi),mul_zero]

theorem weight_monomial (r : K → K) (a : K) (m : ℕ) :
    weight r (C a*X^m) = C (r m*a)*X^m := by
  ext i
  simp only [weight_coeff,coeff_C_mul,coeff_X_pow]
  split <;> simp_all

theorem entry_coeff (a b : ℕ) (f g : K[X]) (k : ℕ) :
    (entry a b f g).coeff k = ∑ ij ∈ Finset.antidiagonal k,
      Units3.cell (a:K) b ij.1 ij.2*f.coeff ij.1*g.coeff ij.2 := by
  rw [entry,mul_assoc,mul_assoc (b-8 : K[X]),← C_eq_natCast,← C_eq_natCast,
    ← map_ofNat (C : K →+* K[X]) 6,← map_ofNat (C : K →+* K[X]) 8,← map_sub,← map_sub,
    coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [coeff_sub,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,GD.radial_coeff,GD.radial_coeff,
    Units3.cell]
  ring

end J2.TwentyFour396
