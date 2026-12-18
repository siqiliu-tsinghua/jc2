module

public import J2.Twenty345.Balance.Shear

/-! # A normalized linear functional on plane polynomials -/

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

def scale := (g.moment (y K^3)).coeff 6

theorem unit : g.scale ≠ 0 ∧ g.moment (y K^3) = C g.scale*X^6 := by
  choose T ht using MomentOrder.moment_table g.table (by decide) (by decide)
  obtain ⟨a,ha,he⟩ := g.toInput.third ht
  simp [scale,g.powers ht,he,ha]

theorem multiple (G : Plane K) : g.moment (y K^3) ∣ g.moment G := by
  rw [g.unit.2]
  refine dvd_trans (b := X^6) ⟨C g.scale⁻¹,?_⟩ ?_
  · rw [mul_right_comm,← map_mul,mul_inv_cancel₀ g.unit.1,map_one,one_mul]
  obtain ⟨α,k,h₀⟩ := g.toInput.spots
  apply X_pow_dvd_iff.mpr
  intro i hi
  exact g.toInput.line_zero h₀ (j := 0) (W := G) (by simp) (by decide) (g.read G _) (by omega)

theorem unit_ne : g.moment (y K^3) ≠ 0 := by
  rw [g.unit.2];exact mul_ne_zero (C_ne_zero.mpr g.unit.1) (pow_ne_zero _ X_ne_zero)

def mean : Plane K →+ K[X] where
  toFun G := (g.multiple G).choose
  map_zero' := by
    apply mul_left_cancel₀ g.unit_ne
    rw [← (g.multiple 0).choose_spec,map_zero,mul_zero]
  map_add' G H := by
    apply mul_left_cancel₀ g.unit_ne
    rw [mul_add,← (g.multiple (G+H)).choose_spec,← (g.multiple G).choose_spec,
      ← (g.multiple H).choose_spec,map_add]

theorem mean_eq (G : Plane K) : g.moment G = g.moment (y K^3)*g.mean G :=
  (g.multiple G).choose_spec

theorem mean_along (A : K[X]) (G : Plane K) : g.mean (along A*G) = A*g.mean G := by
  apply mul_left_cancel₀ g.unit_ne
  rw [← g.mean_eq,g.along_mul,mul_left_comm,← g.mean_eq]

theorem mean_const (z : K) (G : Plane K) : g.mean (mc z*G) = C z*g.mean G := by
  rw [← along_C,g.mean_along]

theorem normalized : g.mean (y K^3) = 1 := by
  apply mul_left_cancel₀ g.unit_ne
  rw [← g.mean_eq,mul_one]

theorem under {j : ℕ} (hj : j < 3) : g.mean (y K^j) = 0 := by
  choose T ht using MomentOrder.moment_table g.table (by decide) (by decide)
  apply mul_left_cancel₀ g.unit_ne
  rw [← g.mean_eq,mul_zero,g.powers ht,g.toInput.lower_zero ht hj]

theorem coefficient (G : Plane K) (i : ℕ) :
    (g.moment G).coeff (i+6) = g.scale*(g.mean G).coeff i := by
  rw [g.mean_eq G,g.unit.2,mul_assoc,coeff_C_mul,mul_comm (X^6),coeff_mul_X_pow]

theorem no_one (hp : coeffX P 1 = 0) (j : ℕ) : (g.mean (y K^j)).coeff 1 = 0 := by
  exact (mul_eq_zero.mp ((g.coefficient _ 1).symm.trans (g.quiet hp j))).resolve_left g.unit.1

theorem limit (ho : Pair (exterior P) o)
    (hj : j+k*2 ≤ 39) (hn : (g.mean (o.Z^j*o.quad t^k)).coeff i ≠ 0) :
    2*i+4 ≤ 3*j+k := by
  have := g.small ho hj (j := j) (k := k) (t := t) (i := i+6)
    (by rw [g.coefficient];exact mul_ne_zero g.unit.1 hn)
  omega

end Window

end J2.Twenty345.Reverse
