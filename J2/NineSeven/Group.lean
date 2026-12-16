module

public import J2.NineSeven.Parent

/-! # The two possible multiplicities at the inner crossing -/

@[expose] public section
noncomputable section
namespace J2.NineSeven
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {b i j w L : ℕ}

open scoped Classical

variable {r p D c k N a l : ℕ}

/-- After taking powers the light roots have multiplicity at most six,
independently of which of the two ratios gave the child. -/
structure Block (r p D c k : ℕ) (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face r 7 D c 9 P Q f J where
  six : p*r = 6
  tall : 1 < k
  root : ∃ t : K, f.rootMultiplicity t = k
  masses : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = k

namespace Block

variable (h : Block r p D c k P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem pos : 0 < p := Nat.pos_of_mul_pos_right (by rw [h.six]; decide : 0 < p*r)

omit [CharZero K] [IsAlgClosed K] in
theorem power : border (P^p) = f^6 := by rw [map_pow,h.first,← pow_mul,mul_comm,h.six]

omit [CharZero K] [IsAlgClosed K] in
theorem monic_power : (border (P^p)).Monic := by rw [h.power]; exact h.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
theorem size : (border (P^p)).natDegree = 54 := by rw [h.power,natDegree_pow,h.degree]

omit [CharZero K] [IsAlgClosed K] in
theorem source_power : RationalSource (P^p) Q (6*D) (7*D) c := by
  have hh := (h.source.power 1).denominator h.pos
  rwa [pow_one,mul_one,← mul_assoc,h.six] at hh

theorem separate (hs : (group f k).card ≤ l)
    (hc : c*6 ≤ 6*D) (hi : i+2*(6*D) < N)
    (hl : ((↑(6*D:ℕ):ℤ)+i-↑(7*D:ℕ))*6 < ↑(6*D:ℕ))
    (hv : ∀ t, f.rootMultiplicity t = k → ∀ q v, w ≤ q →
      Value (center t P^p) (y K^q*center t Q) (p*(r*k)) N i v → v = 0)
    (ht : ∀ j < l*w, AtIndex (P^p) (y K^j*Q) 54 N i 0) : Quiet (P^p) Q N i := by
  refine RatioMoment.separate_group (by decide) (by omega) h.power h.monic h.size hs ?_ ht
  intro t hp q v hq hw
  rcases h.masses t with hh|hh
  · exact ratio_light (h.source_power.centered t) hi (l := 6) (by exact_mod_cast hc)
      (by simpa using hl) (by omega) (by omega) hw
  apply hv t hh q v (hq hh)
  rw [← map_pow,← mul_assoc,h.six,← hh]
  exact hw

theorem direct (hD : D ≤ k) (hd : D < c*k)
    (hs : Sieve.children r 7 D c k (Sieve.survives r 7 k) = false)
    (hab : a.Coprime 7) (he : 7*((r+7)*D-c) = a*((r+7)*k-1))
    (hx : 7*i+a*(6*k-1) < a*(w+7*k))
    (hn : a*(6*k)+a*(w+7*k) ≤ 7*N) (hz : f.rootMultiplicity z = k)
    (q : ℕ) (v : K) (hq : w ≤ q)
    (hv : Value (center z P^p) (y K^q*center z Q) (p*(r*k)) N i v) : v = 0 := by
  have t := h.chart hz hd
  obtain ⟨_,_,path,_,u⟩ := t.forced hs hab he
  obtain ⟨rfl,rfl⟩ := path.trivial t hD
  apply delayed u (p := p) (q := 1) (w := w) (N := N) (i := i) _ hq
  · simpa only [← mul_assoc p,h.six,one_mul] using hx
  · simpa only [← mul_assoc p,h.six,one_mul] using hn
  · simpa only [pow_one] using hv
  exact Nat.mul_pos h.pos (Nat.mul_pos (Nat.zero_lt_of_lt h.left) (Nat.zero_lt_of_lt h.tall))

end Block

end J2.NineSeven
