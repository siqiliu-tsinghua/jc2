module

public import J2.Twenty345.Balance.Square

/-! # The square of the quintic detects the x-cubic term of the center -/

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
variable {g : Window P Q R f J 3} {l : K}

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem density (u : K) :
    g.mean (quint o t b p u^2) = C (l-2*u*q+u^2*p)+o.poly t*C p := by
  have hh := h.sq_quint u 0 (by decide)
  simp only [Nat.reduceAdd,pow_one,pow_zero,one_mul,h.sq0,h.sq1,h.sq2] at hh
  rw [hh]
  simp only [map_add,map_sub,map_mul,map_ofNat,map_pow]
  ring

theorem weighted (hu : q = u*p) :
    g.mean (o.Z*quint o t b p u^2) = g.mean (o.Z*o.quad t^5)+
      C (u^2*q-2*u*l-b^2)-o.poly t*C q := by
  have hh := h.sq_quint u 1 (by decide)
  simp only [Nat.reduceAdd,pow_one,h.sq1,h.sq2,h.sq3] at hh
  rw [hh,hu]
  simp only [map_sub,map_mul,map_ofNat,map_pow]
  ring

theorem cubic (u : K) :
    (g.mean (quint o t b p u^2)).coeff 3 = o.d^2*p := by
  rw [h.density,coeff_add,coeff_mul_C]
  simp only [Bud.poly,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X]
  norm_num

theorem cubic_Z (hu : q = u*p) :
    (g.mean (o.Z*quint o t b p u^2)).coeff 3 = -(o.d^2*q) := by
  have he : (g.mean (o.Z*o.quad t^5)).coeff 3 = 0 := by
    by_contra hn
    have hh := g.limit h.pair (j := 1) (k := 5) (t := t) (i := 3)
      (by decide) (by rwa [pow_one])
    omega
  rw [h.weighted hu,coeff_sub,coeff_add,coeff_mul_C,he]
  simp only [Bud.poly,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X]
  norm_num

end Panel

end J2.Twenty345.Reverse
