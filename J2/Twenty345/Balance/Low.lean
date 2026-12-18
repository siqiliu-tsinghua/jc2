module

public import J2.Twenty345.Balance.Mean

/-! # Low translates and powers of the quadratic coordinate -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}

namespace Window
variable (g : Window P Q R f J 3)

theorem shift_power (o : Bud K) (j i : ℕ) :
    g.mean (o.Z^(j+1)*y K^i) =
      g.mean (o.Z^j*y K^(i+1))-(C o.b*X+C o.s)*g.mean (o.Z^j*y K^i) := by
  rw [show o.Z^(j+1)*y K^i =
    o.Z^j*y K^(i+1)-along (C o.b*X+C o.s)*(o.Z^j*y K^i) by
      rw [pow_succ,pow_succ,Bud.Z,map_add,map_mul,along_C,along_X,along_C];ring,
    map_sub,g.mean_along]

theorem underZ (o : Bud K) (h : j+i < 3) : g.mean (o.Z^j*y K^i) = 0 := by
  induction j generalizing i with
  | zero => rw [pow_zero,one_mul,g.under (by omega)]
  | succ j ih => rw [g.shift_power,ih (by omega),ih (by omega),mul_zero,sub_zero]

theorem atZ (o : Bud K) (h : j+i = 3) : g.mean (o.Z^j*y K^i) = 1 := by
  induction j generalizing i with
  | zero => rw [pow_zero,one_mul,show i = 3 by omega,g.normalized]
  | succ j ih => rw [g.shift_power,ih (by omega),g.underZ _ (by omega),mul_zero,sub_zero]

theorem overZ (o : Bud K) (h : j+i = 4) :
    g.mean (o.Z^j*y K^i) = g.mean (y K^4)-(j:K[X])*(C o.b*X+C o.s) := by
  induction j generalizing i with
  | zero => rw [pow_zero,one_mul,show i = 4 by omega,Nat.cast_zero,zero_mul,sub_zero]
  | succ j ih => rw [g.shift_power,ih (by omega),g.atZ _ (by omega),Nat.cast_succ];ring

theorem fall (o : Bud K) (t : K) (j k : ℕ) :
    g.mean (o.Z^(j+2)*o.quad t^k) = g.mean (o.Z^j*o.quad t^(k+1))+
      o.poly t*g.mean (o.Z^j*o.quad t^k) := by
  rw [show o.Z^(j+2)*o.quad t^k = o.Z^j*o.quad t^(k+1)+along (o.poly t)*(o.Z^j*o.quad t^k)
    by rw [pow_add,pow_succ,Bud.quad];ring,map_add,g.mean_along]

theorem vanishQ (ho : Pair (exterior P) o) (t : K) (hk : k < 4) :
    g.mean (o.quad t^k) = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have := g.limit ho (j := 0) (k := k) (t := t) (i := i) (by omega) (by simpa using hn)
  omega

theorem fixed (ho : Pair (exterior P) o) (t : K) (h : 3*j+k ≤ 5) :
    ∃ a : K, g.mean (o.Z^j*o.quad t^k) = C a := by
  have hd : (g.mean (o.Z^j*o.quad t^k)).natDegree ≤ 0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra hn
    have := g.limit ho (by omega) hn
    omega
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp (le_antisymm hd (Nat.zero_le _))
  exact ⟨a,ha.symm⟩

end Window

end J2.Twenty345.Reverse
