module

public import J2.ThreeNinetyEight.ElevenPhase

/-! # Summation over the four roots of multiplicity five -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363
open scoped Classical

namespace Input
variable (g : Input P Q B f J M)
include g

theorem simple (hi : i ≤ 20) (z : K) (G : Plane K) : Silent P (G*Q) 2 1 1024 i z := by
  rintro v ⟨U,V,hv,hu,hh⟩
  by_contra he
  have ht := hv.power_weight (by decide) hu (by omega) (hh.trans_ne he)
    ((g.source.multiple G).centered z) (by decide)
  omega

theorem outside (e : Quint f A z) (hi : i ≤ 20)
    (ho : i < 16 ∨ ∀ t, f.rootMultiplicity t ≠ 2) (G : Plane K) :
    ∀ t, 0 < f.rootMultiplicity t → t^4 ≠ z^4 →
      Silent P (G*Q) 2 (f.rootMultiplicity t) 1024 i t := by
  intro t ht ht'
  have hw : f.rootMultiplicity t ≤ 2 := by
    by_cases hn : t = 0
    · rw [hn,g.fixed]; decide
    rw [e.orbit.order hn]; exact e.other _ ht'
  by_cases hv : f.rootMultiplicity t = 2
  · have hlt := ho.resolve_right (fun hx => hx _ hv)
    rw [hv]
    intro v hz
    exact weight_early (g.toFace.chart hv (by decide))
      (by decide +kernel) (a := 16) (b := 3) (by decide) rfl (by omega)
      (by decide) hz
  rw [show f.rootMultiplicity t = 1 by omega]
  exact g.simple hi t G


theorem sweep (e : Quint f A z) (hg : Four G 0) (hi : i ≤ 20)
    (ho : i < 16 ∨ ∀ t, f.rootMultiplicity t ≠ 2)
    (hc : 22+i ≡ (3*j+33)+3 [MOD 4]) (hm : Mark P Q (y K^j*G^p) i w) :
    ∃ v : K, Value (center z P) (center z (y K^j*G^p*Q)) 10 1024 i v ∧ w = 4*v := by
  obtain ⟨hp,hq⟩ := g.characters hg j p
  obtain ⟨m,hs,ha⟩ := AtIndex.root_sum (r := 2) (m := 33) hm
    (c := 1) (by rw [map_one,one_mul,g.first]) one_ne_zero g.monic g.degree
    (by decide) (by decide) (by omega)
  have hv (x : K) (hx : x^4 = z^4) :
      Value (center x P) (center x (y K^j*G^p*Q)) 10 1024 i (m x) := by
    have h := ha x ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [e.order hx]; decide))
    rw [e.order hx] at h
    exact h
  refine ⟨m z,hv z rfl,?_⟩
  rw [← hs,← orbit_sum e.nz m (fun t ht =>
    (Cover.agree hp hq (by decide) (a := 3) (by decide) hc (by decide) (by omega)
      e.nz ht (hv z rfl) (hv t ht)).symm)]
  symm
  have hmem (t : K) : t ∈ (X^4-C (z^4)).roots.toFinset ↔ t^4 = z^4 := by
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide) _),
      IsRoot,eval_sub,eval_X_pow,eval_C,sub_eq_zero]
  apply Finset.sum_subset
  · intro t ht
    rw [GD.root_mem e.orbit.full_ne,e.order ((hmem t).mp ht)]
    decide
  intro t ht hx
  have hu := (GD.root_mem e.orbit.full_ne).mp ht
  exact g.outside e hi ho _ _ hu (mt (hmem t).mpr hx) _
    (ha t ((rootMultiplicity_pos g.monic.ne_zero).mp hu))

theorem turn (e : Quint f A z) (hg : Four G 0) (hp : p ≤ 3)
    (ho : p ≤ 1 ∨ ∀ t, f.rootMultiplicity t ≠ 2)
    (hj : (j+2*p)%4 = 2) (hm : Leading P Q G j p w) :
    ∃ v : K, Value (center z P) (center z (y K^j*G^p*Q)) 10 1024 (12+2*p) v ∧ w = 4*v := by
  exact g.sweep e hg (by omega) (ho.imp_left (by omega)) (by
    rw [Nat.modEq_iff_dvd]; push_cast; omega) hm

end Input

end J2.ThreeNinetyEight.ExtraEleven
