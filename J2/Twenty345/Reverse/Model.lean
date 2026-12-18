module

public import J2.Twenty345.Reverse.Margin
public import J2.Residue.LinearWeight

/-! # A quadratic test polynomial for the two conjugate centers -/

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

omit [CharZero K] [IsAlgClosed K]
theorem lift_mul (hg : Level (dir 2 3) G j) (hh : Level (dir 2 3) H' k) :
    liftAt (j+k) (G*H') = liftAt j G*liftAt k H' := by
  rw [liftAt,Nat.cast_add,add_mul]
  exact hg.reindex_mul hh _

theorem lift_pow (hg : Level (dir 2 3) G j) (k : ℕ) :
    liftAt (k*j) (G^k) = liftAt j G^k := by
  rw [liftAt,Nat.cast_mul,mul_assoc]
  exact hg.reindex_pow ..

theorem lift_x (i j : ℕ) :
    liftAt (K := K) j (x K^i) = x K^(j*3-i*2) := by
  rw [show x K^i = MvPolynomial.monomial (idx i 0) 1 by simp [monomial_pair],liftAt,reindex_term]
  simp [wt_idx,show ((j:ℤ)*3-i*2).toNat = j*3-i*2 by omega]

theorem lift_y (j : ℕ) :
    liftAt (K := K) j (y K^j) = y K^j := reindex_ypow K (dir 2 3) j

namespace Bud
variable (o : Bud K)

def Z : Plane K := y K-(mc o.b*x K+mc o.s)
def poly (t : K) : K[X] :=
  C (o.d^2)*X^3+C (2*o.d*o.e)*X^2+C (o.e^2+2*o.d*o.g)*X+C t
def quad (t : K) := o.Z^2-along (o.poly t)

theorem levelZ : Level (dir 2 3) o.Z 1 :=
  (bound_y K _).sub ((((bound_x _ _).C_mul o.b).mono (by decide : dir 2 3 0 ≤ 3)).add
    ((bound_C _ o.s).mono (by decide : (0:ℤ) ≤ 3)))

theorem along_poly (t : K) : along (o.poly t) =
    mc (o.d^2)*x K^3+mc (2*o.d*o.e)*x K^2+mc (o.e^2+2*o.d*o.g)*x K+mc t := by
  simp only [poly,map_add,map_mul,map_pow,along_C,along_X]

theorem levelQ (t : K) : Level (dir 2 3) (o.quad t) 2 := by
  rw [quad,along_poly]
  have hx := bound_x K (dir 2 3)
  have hp : Level (dir 2 3) (o.Z^2) 2 := o.levelZ.pow 2
  apply hp.sub
  refine Bound.add (Bound.add (Bound.add ((hx.pow 3).C_mul _) ?_) ?_) ?_
  · exact ((hx.pow 2).C_mul _).mono (by decide)
  · exact (hx.C_mul _).mono (by decide)
  · exact (bound_C _ _).mono (by decide)

theorem endZ :
    o.endAt (liftAt 1 o.Z) = mc o.d+mc o.e*x K^2+mc o.g*x K^4+x K^5*y K := by
  have h₁ : liftAt 1 (y K) = y K := by simpa using lift_y (K := K) 1
  have h₂ : liftAt 1 (x K) = x K := by simpa using lift_x (K := K) 1 1
  rw [Z,map_sub,map_add,h₁,show liftAt 1 (mc o.b*x K) = mc o.b*liftAt 1 (x K)
    from reindex_C_mul ..,h₂,show liftAt 1 (mc o.s) = mc o.s*x K^3 from reindex_C ..]
  simp only [endAt,row,map_sub,map_add,map_mul,map_pow,subst_y,subst_C,subst_x]
  ring

theorem endPoly (t : K) : o.endAt (liftAt 2 (along (o.poly t))) =
    mc (o.d^2)+mc (2*o.d*o.e)*x K^2+mc (o.e^2+2*o.d*o.g)*x K^4+mc t*x K^6 := by
  have he (a : K) (W : Plane K) : liftAt 2 (mc a*W) = mc a*liftAt 2 W := reindex_C_mul ..
  have hx : liftAt 2 (x K) = x K^4 := by simpa using lift_x (K := K) 1 2
  rw [along_poly]
  simp only [map_add (liftAt 2),he,lift_x,hx,
    show liftAt 2 (mc t) = mc t*x K^6 from reindex_C ..]
  norm_num [endAt]
end Bud

end J2.Twenty345.Reverse
