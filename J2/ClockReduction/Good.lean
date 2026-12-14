module

public import J2.ClockReduction.Scale

/-! # Good reduction for a bounded signed configuration -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {w : ι → ℤ}
    {x : ι → K} {c : K} {p : ℕ}

/-- At a prime larger than every nonzero partial sum of the signed
weights, all the sites remain distinct after affine normalization. -/
theorem Signed.good (h : Signed s x w c (C 1)) (hc : c ≠ 0)
    (A : ValuationSubring K) [CharP (ResidueField A) p] [Fact p.Prime]
    (hs : 1 < s.card) (hp : s.card ≤ p+1)
    (hb : ∀ t ⊆ s, (∑ i ∈ t, w i).natAbs < p) :
    ∃ (y : ι → A) (a d : K) (r : ResidueField A), d ≠ 0 ∧
      (∀ i ∈ s, x i = a+d*A.subtype (y i)) ∧ r ≠ 0 ∧
      Set.InjOn (red y) s ∧ Signed s (red y) w r (C 1) := by
  obtain ⟨y,a,d,u,hd,he,hu,hi,hy,hv⟩ :=
    h.normalize hc A hs (h.injective hc one_ne_zero)
  obtain ⟨z,_,b,hb',hez⟩ := hv.unit hi (by rw [Polynomial.map_C,map_one]) one_ne_zero hy hp
  have hn : residue A u ≠ 0 := by
    intro hz
    let k := ∑ i ∈ fibre s (red y) z, w i
    have hk : k ≠ 0 := by
      intro h₀
      change (k:A) = _ at hez
      rw [h₀,Int.cast_zero] at hez
      exact mul_ne_zero hu hb'.ne_zero hez.symm
    have ht : (p:ℤ) ∣ k := by
      rw [← CharP.intCast_eq_zero_iff (ResidueField A) p,← map_intCast (residue A)]
      change (k:A) = _ at hez
      rw [hez,map_mul,hz,zero_mul]
    have hv := Int.natAbs_dvd_natAbs.mpr ht
    rw [Int.natAbs_natCast] at hv
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk))
      (hb _ (fibre_sub _ _ _)) hv
  have ht := hv.map (residue A)
  rw [Polynomial.map_C,map_one] at ht
  exact ⟨y,a,d,_,hd,he,hn,ht.injective hn one_ne_zero,ht⟩

end J2.ClockReduction
