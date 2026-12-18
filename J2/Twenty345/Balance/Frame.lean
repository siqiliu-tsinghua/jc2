module

public import J2.Twenty345.Balance.Center
public import J2.TwoRoots.Variation

/-! # Fixing the residual freedom in the quadratic test -/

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

structure Frame (g : Window P Q R f J 3) (o : Bud K) (t : K) : Prop where
  quiet : coeffX P 1 = 0
  pair : Pair (exterior P) o
  fifth : g.mean (o.Z*o.quad t^2) = 0

theorem frame (h : Input P Q R f J) :
    ∃ U V W, ∃ g : Window U V W f J 3, ∃ o t, Frame g o t := by
  obtain ⟨_,_,_,g⟩ := Variation.window h
  obtain ⟨U,V,W,g,hp⟩ := g.normalize
  obtain ⟨o,ho⟩ := g.pair
  obtain ⟨t,ht⟩ := g.adjust ho
  exact ⟨U,V,W,g,o,t,hp,ho,ht⟩

variable {g : Window P Q R f J 3}

namespace Frame
variable (h : Frame g o t)
include h

theorem static : o.b = 0 := g.fixed_center h.quiet h.pair

theorem zquiet (j i : ℕ) : (g.mean (o.Z^j*y K^i)).coeff 1 = 0 := by
  induction j generalizing i with
  | zero => rw [pow_zero,one_mul,g.no_one h.quiet]
  | succ j ih =>
    rw [g.shift_power,h.static,map_zero,zero_mul,zero_add,coeff_sub,coeff_C_mul,
      ih,ih,mul_zero,sub_zero]

theorem Dquiet : (o.poly t).coeff 1 = 0 := by
  have ht := h.zquiet 5 0
  rw [pow_zero,mul_one,g.fifthZ o t,h.fifth,zero_add,← map_ofNat C 2,coeff_C_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem linear (j k : ℕ) : (g.mean (o.Z^j*o.quad t^k)).coeff 1 = 0 := by
  induction k generalizing j with
  | zero => simpa using h.zquiet j 0
  | succ k ih =>
    have he := g.fall o t j k
    rw [eq_sub_iff_add_eq.mpr he.symm,coeff_sub,TwoRoots.coeff_one_mul,h.Dquiet,ih,ih]
    ring

theorem constant (hjk : 3*j+k ≤ 7) :
    ∃ a, g.mean (o.Z^j*o.quad t^k) = C a := by
  suffices (g.mean (o.Z^j*o.quad t^k)).natDegree = 0 by
    obtain ⟨a,ha⟩ := natDegree_eq_zero.mp this
    exact ⟨a,ha.symm⟩
  apply Nat.eq_zero_of_le_zero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = 1
  · rw [he]; exact h.linear j k
  by_contra hn
  have := g.limit h.pair (by omega) hn
  omega

end Frame

end J2.Twenty345.Reverse
