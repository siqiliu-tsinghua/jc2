module

public import J2.Good.Specialize

/-! # The first two variations of the degree-seven input -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Formal
open Polynomial Good

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Discard the first n coefficients. For a series W^a p(W⁻⁷) this gives the
negative powers when n = ⌊a/7⌋+1. -/
def high (n : ℕ) (p : R[X]) :=
  p - ∑ i ∈ Finset.range n, C (p.coeff i)*X^i

theorem coeff_high (n : ℕ) (p : R[X]) (i : ℕ) :
    (high n p).coeff i = if i < n then 0 else p.coeff i := by
  simp [high,Finset.mem_range]
  split <;> simp

/-- An affine weight on the two indices of a convolution. -/
def mix (a b c : ℤ) (p q : R[X]) :=
  C (a:R)*(p*q) + C (b:R)*(X*derivative p*q) + C (c:R)*(p*(X*derivative q))

/-- The first variation is stored with a factor of 11. -/
def first (k : R[X]) := mix 0 (-7) 77 (high 16 (k^11)) k

def part (f k : R[X]) := high 32 (f^2*first k)

/-- Twice the second variation, with the same factor of 11. -/
def second (f k : R[X]) :=
  mix (-119) 0 7 (high 16 (k^11)) (first k) + mix 119 (-7) 70 (part f k) k

/-- The obstruction of weight 37, with denominators cleared by 11². -/
def obstruction (f k : R[X]) : R :=
  k.coeff 2 * (11*(k*second f k).coeff 35 + (first k ^ 2).coeff 35) -
  2*(first k).coeff 18*(k*first k).coeff 19 - 11*(k^2).coeff 4*(second f k).coeff 33

theorem high_map (φ : R →+* S) (n : ℕ) (p : R[X]) :
    high n (p.map φ) = (high n p).map φ := by
  ext i
  rw [coeff_map,coeff_high,coeff_high,coeff_map]
  split <;> simp

theorem mix_map (φ : R →+* S) (a b c : ℤ) (p q : R[X]) :
    mix a b c (p.map φ) (q.map φ) = (mix a b c p q).map φ := by
  simp only [mix,Polynomial.map_mul,Polynomial.map_add,map_X,map_intCast,Polynomial.map_intCast,derivative_map]

theorem first_map (φ : R →+* S) (k : R[X]) :
    first (k.map φ) = (first k).map φ := by
  simp only [first,← Polynomial.map_pow,high_map,mix_map]

theorem part_map (φ : R →+* S) (f k : R[X]) :
    part (f.map φ) (k.map φ) = (part f k).map φ := by
  simp only [part,← Polynomial.map_pow,first_map,← Polynomial.map_mul,high_map]

theorem second_map (φ : R →+* S) (f k : R[X]) :
    second (f.map φ) (k.map φ) = (second f k).map φ := by
  simp only [second,← Polynomial.map_pow,high_map,first_map,part_map,mix_map,Polynomial.map_add]

theorem obstruction_map (φ : R →+* S) (f k : R[X]) :
    obstruction (f.map φ) (k.map φ) = φ (obstruction f k) := by
  simp only [obstruction,first_map,second_map,← Polynomial.map_mul,← Polynomial.map_pow,
    coeff_map,map_sub,map_add,map_mul,map_ofNat]

variable {K : Type*} [Field K]

theorem coeff_mix (a b c : ℤ) (p q : K[X]) (n : ℕ) :
    (mix a b c p q).coeff n =
      ∑ i ∈ Finset.range (n+1), ((a:K)+b*i+c*↑(n-i))*p.coeff i*q.coeff (n-i) := by
  change (C (a:K)*(p*q) + C (b:K)*(GD.radial p*q) + C (c:K)*(p*GD.radial q)).coeff _ = _
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*q.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (GD.radial p).coeff i*q.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*(GD.radial q).coeff j),
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GD.radial_coeff,GD.radial_coeff]
  ring

end J2.SevenTen.Formal
