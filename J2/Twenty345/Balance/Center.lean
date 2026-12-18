module

public import J2.Twenty345.Balance.Low

/-! # The fourth and fifth moments determine the moving center and the lower terms -/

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

theorem fourthZ (ho : Pair (exterior P) o) : g.mean (o.Z^4) = 0 := by
  have h := g.fall o 0 2 0
  have hh := g.fall o 0 0 1
  have ht := g.fall o 0 0 0
  simp only [Nat.reduceAdd,pow_zero,pow_one,one_mul,mul_one] at h hh ht
  have h₁ : g.mean (o.quad 0) = 0 := by simpa using g.vanishQ ho 0 (k := 1) (by decide)
  have h₂ : g.mean (1 : Plane K) = 0 := by simpa using g.vanishQ ho 0 (k := 0) (by decide)
  rw [h₁,h₂,mul_zero,add_zero] at ht
  rw [g.vanishQ ho _ (by decide),h₁,mul_zero,add_zero] at hh
  exact h.trans (by rw [ht,hh,mul_zero,add_zero])

include g in
theorem fixed_center (hp : coeffX P 1 = 0) (ho : Pair (exterior P) o) : o.b = 0 := by
  have hh := g.overZ o (j := 4) (i := 0) (by decide)
  rw [pow_zero,mul_one,g.fourthZ ho] at hh
  have he := congrArg (fun p : K[X] => p.coeff 1) hh
  simp only [coeff_zero,coeff_sub,g.no_one hp,Nat.cast_ofNat,← map_ofNat C 4,
    coeff_C_mul,coeff_add,coeff_C] at he
  norm_num at he
  exact he

theorem Z (o : Bud K) : g.mean o.Z = 0 := by
  simpa using g.underZ o (j := 1) (i := 0) (by decide)

theorem ZQ (o : Bud K) (t : K) : g.mean (o.Z*o.quad t) = 1 := by
  have hh := g.fall o t 1 0
  have he := g.atZ o (j := 3) (i := 0) (by decide)
  simp only [Nat.reduceAdd,pow_zero,pow_one,mul_one,g.Z,mul_zero,add_zero] at hh he
  exact hh.symm.trans he

theorem fifthZ (o : Bud K) (t : K) :
    g.mean (o.Z^5) = g.mean (o.Z*o.quad t^2)+2*o.poly t := by
  have h := g.fall o t 3 0
  have hh := g.fall o t 1 1
  have he := g.atZ o (j := 3) (i := 0) (by decide)
  simp only [Nat.reduceAdd,pow_zero,pow_one,mul_one,g.ZQ] at h hh he
  rw [h,hh,he]
  ring

theorem adjust (ho : Pair (exterior P) o) : ∃ t : K, g.mean (o.Z*o.quad t^2) = 0 := by
  obtain ⟨a,ha⟩ := g.fixed ho 0 (j := 1) (k := 2) (by decide)
  rw [pow_one] at ha
  have he := (g.fifthZ o (a/2)).symm.trans (g.fifthZ o 0)
  have hc : 2*C (a/2) = C a := by
    simpa only [map_mul,map_ofNat] using congrArg C (by ring : (2:K)*(a/2) = a)
  rw [ha,Bud.poly,Bud.poly,map_zero] at he
  exact ⟨a/2,by linear_combination he - hc⟩

end Window

end J2.Twenty345.Reverse
