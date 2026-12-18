module

public import J2.Seven360.Double.Tests

/-! # The visible entries of the local moment table -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open MomentOrder Sampling

variable {v : K} {y' : ℕ → K → ℕ → K}

theorem Sampling.second (h : Sampling P Q a f n y')
    (ht : ∀ j ≤ 12, Probe P (y K^j*Q) f 40 n 6 ((L' j).coeff 6)) :
    (L' 12).coeff 6-6*a*(L' 9).coeff 6+9*a^2*(L' 6).coeff 6-4*a^3*(L' 3).coeff 6 = 0 := by
  have hg : (test a).natDegree ≤ 12 := by
    unfold test
    apply (natDegree_mul_le).trans
    apply le_trans (Nat.add_le_add (natDegree_mul_le) le_rfl)
    rw [natDegree_X_pow,natDegree_pow,natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]
  have hh : Probe P (vertical (test a)*Q) f 40 n 6
      ((L' 12).coeff 6 + (-6*a)*(L' 9).coeff 6 + (9*a^2)*(L' 6).coeff 6 +
        (-4*a^3)*(L' 3).coeff 6) := by
    have he : test a = X^12+C (-6*a)*X^9+C (9*a^2)*X^6+C (-4*a^3)*X^3 := by
      simp only [test,map_neg,map_mul,map_pow,map_ofNat]
      ring
    rw [he]
    generalize (-6*a) = c₁, (9*a^2) = c₂, (-4*a^3) = c₃
    simp only [map_add,map_mul,map_pow,vertical_X,vertical_C,add_mul,mul_assoc]
    exact (((ht 12 le_rfl).add ((ht 9 (by decide)).scale c₁)).add
      ((ht 6 (by decide)).scale c₂)).add ((ht 3 (by decide)).scale c₃)
  have hu := (h.reads 6 le_rfl).sum (by decide) (by have := h.depth;omega) hh hg
  rw [Finset.sum_eq_zero (fun z hz => Finset.sum_eq_zero
    (fun p hp => h.at_second hz (Nat.le_of_lt_succ (Finset.mem_range.mp hp))))] at hu
  linear_combination -hu

structure Values (a : K) (L : ℕ → K[X]) : Prop where
  nonzero : a ≠ 0
  vanish : ∀ j ≤ 12, X^5 ∣ L j
  spread : ∀ j : ℕ, 0 < j → j+3 ≤ 12 → (L (j+3)).coeff 5 = a*(L j).coeff 5
  next : (L 12).coeff 6-6*a*(L 9).coeff 6+9*a^2*(L 6).coeff 6-4*a^3*(L 3).coeff 6 = 0

theorem Spectrum.values (h : Spectrum P Q a) (hn : 23 ≤ n)
    (ht : Minors.Table P Q T 40 n 6 L')
    (hb : border P = C ((slice P 40).eval 0)*border T)
    (hu : (slice P 40).eval 0 ≠ 0) : Values a L' := by
  have hl (i j : ℕ) (hj : j ≤ 12) :
      Probe P (y K^j*Q) (border T) 40 n i ((L' j).coeff i) := by
    obtain ⟨R,hr,he⟩ := ht j hj
    exact ⟨T,R,hr,rfl,by rw [← he,slice_coeff]⟩
  obtain ⟨R,hr,_⟩ := ht 0 (by decide)
  choose! b' hb' using fun i (hi : i ≤ 6) =>
    readings (fun j hj => hl i j hj) (by decide) (by omega : i < n)
  have hs : Sampling P Q a (border T) n b' := by
    refine ⟨h,hn,hr.monic.border_ne,fun z => ?_,hb'⟩
    rw [hb,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hu) hr.monic.border_ne),
      rootMultiplicity_C,zero_add]
  refine ⟨h.nonzero,?_,fun j hj hj' => hs.first hj hj' (hl _ j (by omega)) (hl _ _ hj'),
    hs.second (hl 6)⟩
  intro j hj
  obtain ⟨S,hS,he⟩ := ht j hj
  rw [← he]
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [slice_coeff]
  by_contra hh
  have := hS.power_global (by decide) (by omega : i+2*8 < n) hh (h.src.multiple _) (by decide)
  omega

end Double

end J2.Seven360
