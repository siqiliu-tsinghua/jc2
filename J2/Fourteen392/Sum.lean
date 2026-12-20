module

public import J2.Fourteen392.Angular
public import J2.Orbit360.Amplitudes

/-! # A quartic on the sum of eight oriented amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

open ClockReduction Orbit360
variable {u s : Finset K}

theorem Twelve.sum (h : Twelve P Q f J) (hm : Mixed f) (hs : EightSites f u) :
    ∃ v : K → K, (∀ i ∈ u, v i^3 = mass u i^4) ∧
      FivePairs.Quartic (2*(∑ i ∈ u, v i)^3) := by
  obtain ⟨v,hv⟩ := h.trace
  let l := (sites u id).eval 0
  have hl : l ≠ 0 := hs.unit
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (-12*l^4/J) (by decide : 0 < 3)
  rw [eq_div_iff h.jn] at hq
  refine ⟨fun i => q*(i^4*v 0 i),?_,?_⟩
  · intro i hi
    have h₀ : i ≠ 0 := fun he => hs.nz (he ▸ hi)
    have hc := hv.cube h (hs.order i hi)
    rw [hs.slope hi] at hc
    have hg : gap u id i ≠ 0 := gap_ne hi (Set.injOn_id _)
    apply mul_right_cancel₀ (mul_ne_zero (show (12:K) ≠ 0 by norm_num)
      (pow_ne_zero 4 (mul_ne_zero h₀ hg)))
    have he : mass u i*i*gap u id i = -l := mass_gap hi
    linear_combination q^3*hc-hq-12*(mass u i*i*gap u id i-l)*((mass u i*i*gap u id i)^2+l^2)*he
  have ht := hv.sum 4 (by decide)
  rw [hs.roots,Finset.sum_insert hs.nz] at ht
  have h₀ : (∑ i ∈ u, i^4*v 0 i) = -(v 4 0) := by
    rw [← eq_neg_of_add_eq_zero_right ht]
    exact Finset.sum_congr rfl fun i hi => (hv.weight h (hs.order i hi) (by decide)).symm
  have hc : Value P (y K^4*Q) 12 160 3 (v 4 0) := by
    have hz := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by
      rw [hm.1]; decide)
    simpa only [hm.1,center,map_zero,add_zero,subst_id] using hv.value 4 (by decide) 0 hz
  convert h.central hm hs hc using 1
  rw [← Finset.mul_sum,h₀,eq_div_iff h.jn]
  exact (show 2*(q*(-v 4 0))^3*J = 24*v 4 0^3*l^4 by linear_combination -2*v 4 0^3*hq)


end J2.Fourteen392
