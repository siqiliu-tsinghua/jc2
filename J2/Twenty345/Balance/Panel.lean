module

public import J2.Twenty345.Balance.Test

/-! # The two central sequences have four constant entries -/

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

structure Panel (g : Window P Q R f J 3) (o : Bud K) (t b p q l : K) : Prop
    extends Frame g o t where
  A4 : g.mean (o.quad t^4) = C p
  A5 : g.mean (o.quad t^5) = C l
  B3 : g.mean (o.Z*o.quad t^3) = C b
  B4 : g.mean (o.Z*o.quad t^4) = C q

theorem Frame.panel (h : Frame g o t) : ∃ b p q l, Panel g o t b p q l := by
  obtain ⟨p,hp⟩ := h.constant (j := 0) (k := 4) (by decide)
  obtain ⟨l,hl⟩ := h.constant (j := 0) (k := 5) (by decide)
  obtain ⟨b,hb⟩ := h.constant (j := 1) (k := 3) (by decide)
  obtain ⟨q,hq⟩ := h.constant (j := 1) (k := 4) (by decide)
  simp only [pow_zero,pow_one,one_mul] at hp hl hb hq
  exact ⟨b,p,q,l,h,hp,hl,hb,hq⟩

def quart (o : Bud K) (t b : K) := o.quad t^2-mc b
def quint (o : Bud K) (t b p u : K) := (o.Z-mc u)*quart o t b-mc p

namespace Window
variable (g : Window P Q R f J 3)

theorem by_quart (o : Bud K) (t b : K) (j : ℕ) :
    g.mean (o.Z^j*quart o t b) = g.mean (o.Z^j*o.quad t^2)-C b*g.mean (o.Z^j) := by
  rw [quart,mul_sub,map_sub,mul_comm _ (mc b),g.mean_const]

theorem by_quint (o : Bud K) (t b p u : K) (j : ℕ) :
    g.mean (o.Z^j*quint o t b p u) =
      g.mean (o.Z^(j+1)*quart o t b)-C u*g.mean (o.Z^j*quart o t b)-C p*g.mean (o.Z^j) := by
  rw [show o.Z^j*quint o t b p u =
    o.Z^(j+1)*quart o t b-mc u*(o.Z^j*quart o t b)-mc p*o.Z^j by rw [quint,pow_succ];ring,
    map_sub,map_sub,g.mean_const,g.mean_const]

theorem Z₀ (ho : Pair (exterior P) o) (j : ℕ) (hj : j ≤ 4) :
    g.mean (o.Z^j) = if j = 3 then 1 else 0 := by
  split
  · subst j
    simpa using g.atZ o (j := 3) (i := 0) (by decide)
  by_cases he : j = 4
  · rw [he,g.fourthZ ho]
  simpa using g.underZ o (j := j) (i := 0) (by omega)

end Window

end J2.Twenty345.Reverse
