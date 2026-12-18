module

public import J2.Twenty345.Balance.Displace

/-! # First pairings of the squares of the moving quartic and quintic -/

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

theorem sq_quart (j : ℕ) (hj : j ≤ 3) :
    g.mean (o.Z^j*quart o t b^2) =
      g.mean (o.Z^j*o.quad t^4)-C (b^2)*g.mean (o.Z^j) := by
  rw [show o.Z^j*quart o t b^2 =
    o.Z^j*o.quad t^4-mc (2*b)*(o.Z^j*quart o t b)-mc (b^2)*o.Z^j by
      rw [quart,map_mul,map_ofNat,map_pow];ring,map_sub,map_sub,g.mean_const,g.mean_const,
    h.against4 _ (by omega),mul_zero,sub_zero]

theorem sq0 : g.mean (quart o t b^2) = C p := by
  have he := h.sq_quart 0 (by decide)
  rw [h.plain _ (by decide)] at he
  simpa [h.A4] using he

theorem sq1 : g.mean (o.Z*quart o t b^2) = C q := by
  have he := h.sq_quart 1 (by decide)
  rw [h.plain _ (by decide)] at he
  simpa [h.B4] using he

theorem sq2 : g.mean (o.Z^2*quart o t b^2) = C l+o.poly t*C p := by
  have he := h.sq_quart 2 (by decide)
  have hh := g.fall o t 0 4
  rw [h.plain _ (by decide)] at he
  simp only [Nat.reduceAdd,pow_zero,one_mul,h.A4,h.A5] at hh
  simpa [hh] using he

theorem sq3 : g.mean (o.Z^3*quart o t b^2) =
    g.mean (o.Z*o.quad t^5)+o.poly t*C q-C (b^2) := by
  have he := h.sq_quart 3 (by decide)
  have hh := g.fall o t 1 4
  rw [h.plain _ (by decide)] at he
  simp only [Nat.reduceAdd,pow_one,h.B4] at hh
  simpa [hh] using he

theorem sq_quint (u : K) (j : ℕ) (hj : j ≤ 1) :
    g.mean (o.Z^j*quint o t b p u^2) =
      g.mean (o.Z^(j+2)*quart o t b^2)-C (2*u)*g.mean (o.Z^(j+1)*quart o t b^2)+
      C (u^2)*g.mean (o.Z^j*quart o t b^2) := by
  have hh := h.plain j (by omega)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at hh
  rw [show o.Z^j*quint o t b p u^2 =
    o.Z^(j+2)*quart o t b^2-mc (2*u)*(o.Z^(j+1)*quart o t b^2)+
      mc (u^2)*(o.Z^j*quart o t b^2)-mc (2*p)*(o.Z^(j+1)*quart o t b)+
      mc (2*p*u)*(o.Z^j*quart o t b)+mc (p^2)*o.Z^j by
        simp only [quint,pow_add,map_mul,map_ofNat,map_pow];ring]
  simp only [map_add g.mean,map_sub g.mean,g.mean_const,h.against4 (j+1) (by omega),h.against4 j (by omega),hh,
    mul_zero,sub_zero,add_zero]

end Panel

end J2.Twenty345.Reverse
