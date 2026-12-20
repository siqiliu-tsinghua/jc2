module

public import J2.FourHundred.QuarticOrbitInput

/-! # Separating the three heavy centers and four light centers -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles MomentOrder
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

abbrev sites (f : K[X]) := (f^4).roots.toFinset

variable {A : ℕ → K → ℕ → K}

structure Run (P Q : Plane K) (f L : K[X]) (J : K) (A : ℕ → K → ℕ → K) : Prop
    extends Scene P Q f L J where
  values : ∀ i ≤ 31, Readings (P^2) Q (f^4) 512 i 10 (A i)

omit [CharZero K] in
theorem start (h : Scene P Q f L J) : ∃ A, Run P Q f L J A := by
  have u (i : ℕ) : ∃ a, i ≤ 31 → Readings (P^2) Q (f^4) 512 i 10 a := by
    by_cases hi : i ≤ 31
    · obtain ⟨_,hb⟩ := probes h i
      obtain ⟨a,ha⟩ := readings hb (by decide) (by omega : i < 512)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose A ha using u
  exact ⟨A,h,ha⟩

def Past (A : ℕ → K → ℕ → K) (f : K[X]) (i : ℕ) :=
  ∀ j < i, ∀ z ∈ sites f, ∀ p ≤ 10, A j z p = 0

namespace Run

variable (h : Run P Q f L J A)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem mem : z ∈ sites f ↔ 0 < f.rootMultiplicity z := by
  rw [sites,GD.root_mem (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  omega

omit [IsAlgClosed K] in
theorem orders (hz : z ∈ sites f) :
    f.rootMultiplicity z = 4 ∨ f.rootMultiplicity z = 2 := by
  by_cases he : z = 0
  · exact .inr (he.symm ▸ h.orbit.order_zero)
  have hp := h.mem.mp hz
  rw [h.orbit.order he] at hp ⊢
  have h₁ := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hp,rfl⟩
  simpa [h.masses] using h₁

theorem site : ∃ z ∈ sites f, f.rootMultiplicity z = 4 := by
  obtain ⟨t,ht,he⟩ := (Opposite.masses_mem L).mp
    (show 4 ∈ Opposite.masses L by simp [h.masses])
  obtain ⟨z,hz,hz'⟩ := h.orbit.realize t
    (fun u => by subst t; exact h.orbit.nz ((mem_roots h.orbit.ne).mp
      (Multiset.mem_toFinset.mp ht)))
  have hs := hz'.trans he
  exact ⟨z,h.mem.mpr (by rw [hs]; decide),hs⟩

theorem count (φ : ℕ → ℕ) (h₀ : φ 0 = 0) :
    ∑ z ∈ sites f, φ (f.rootMultiplicity z) = φ 2+3*(φ 4+φ 2) := by
  have he : sites f = f.roots.toFinset :=
    Finset.ext fun _ => h.mem.trans (GD.root_mem h.monic.ne_zero).symm
  rw [he,h.orbit.sum φ h₀,h.orbit.order_zero,← Opposite.masses_sum,h.masses]
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem at_site (hi : i ≤ 31) (hz : z ∈ sites f) (hp : p ≤ 10) :
    Value ((center z P)^2) (y K^p*center z Q) (4*f.rootMultiplicity z) 512 i (A i z p) := by
  have u := h.values i hi z hz p hp
  rwa [map_pow,order_pow h.monic.ne_zero] at u

omit [CharZero K] [IsAlgClosed K] in
theorem before (hi : i ≤ 31) (h₀ : Past A f i) (hz : z ∈ sites f) :
    Before ((center z P)^2) (center z Q) (4*f.rootMultiplicity z) 512 i 10 := by
  intro j hj p hp
  rw [← h₀ j hj z hz p hp]
  exact h.at_site (by omega) hz hp

omit [CharZero K] in
theorem vanish (hi : i ≤ 31) (hd : d ≤ 10) (he : 21+d ≤ i) (h₀ : Past A f i)
    (hp : p < d) : Probe (P^2) (y K^p*Q) (f^4) 80 512 i 0 := by
  refine h.pressure hi he ?_ p hp
  intro q hq j hj v hv
  have hu := (h.values j (by omega)).sum (by decide : 0 < 80) (by omega)
    (g:=X^q) (v:=v) (by simpa using hv) (by simp;omega)
  rw [← hu]
  refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun l hl => ?_
  rw [h₀ j hj t ht l (by have := Finset.mem_range.mp hl;omega),mul_zero]

theorem isolate (hi : i ≤ 31) (hd : d ≤ 10) (he : 21+d ≤ i)
    (h₀ : Past A f i) (φ : ℕ → ℕ) (hφ : φ 0 = 0) (hc : φ 2+3*(φ 4+φ 2) ≤ d)
    (hz : z ∈ sites f) (hp : p ≤ d) (ht : φ (f.rootMultiplicity z) = p+1)
    (hu : ∀ t ∈ sites f, ∀ q ≤ 10, φ (f.rootMultiplicity t) ≤ q → A i t q = 0) :
    A i z p = 0 := by
  by_contra hn
  have hs : (∑ t ∈ sites f, φ (f.rootMultiplicity t)) ≤ d := (h.count φ hφ).trans_le hc
  apply (not_lt_of_ge hs)
  refine separate hz hp hn ht (fun t h' q hq => hu t h' q (by omega)) ?_
  intro g hg
  have hr : Readings (P^2) Q (f^4) 512 i d (A i) :=
    fun t h' q hq => h.values i hi t h' q (by omega)
  exact hr.sum (by decide : 0 < 80) (by omega)
    (Probe.zero_poly (fun _ => h.vanish hi hd he h₀) hg) hg.le

end Run

end J2.FourHundred.QuarticOrbit
