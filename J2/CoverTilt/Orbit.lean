module

public import J2.CoverTilt.Reverse
public import J2.GD.Positive.Normalize
public import J2.Opposite.Masses

/-! # A single nonzero orbit becomes a power of a linear polynomial -/

@[expose] public section
noncomputable section
namespace J2.CoverTilt
open Polynomial Residue Moment Poles

variable {K : Type*} [Field K] {P Q U V : Plane K}
  {m n k l v i j : ℕ} {a b z : K} {f g : Polynomial K}
open Opposite

theorem single [IsAlgClosed K] (hf : f ≠ 0) (ho : Orbits (GD.unitLeading f) g v k)
    (hl : masses g = [i]) :
    ∃ z : K, z ≠ 0 ∧ ∀ (a : K) (r : ℕ), ∃ b, C a*f^r =
      C b*(X^(r*k)*expand K v ((X-C z)^(r*i))) := by
  classical
  obtain ⟨z,hz,ht⟩ := (masses_mem g).mp (show i ∈ masses g by simp [hl])
  have hn : z ≠ 0 := by
    intro he
    subst z
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hz))
  have hm : g.Monic := by
    have hh := GD.unit_monic hf
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand ho.pp] at hh
    exact hh
  have hd : g.natDegree = i := by rw [← masses_total,hl]; simp
  have he : g = (X-C z)^i := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C z).pow i) hm (by simpa only [ht] using pow_rootMultiplicity_dvd g z)
    (by rw [hd,natDegree_pow,natDegree_X_sub_C,mul_one])
  have hs : f = C f.leadingCoeff*(X^k*expand K v ((X-C z)^i)) := by
    rw [← he,← ho.split,GD.unitLeading,mul_comm, mul_assoc,← map_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf),map_one,mul_one]
  refine ⟨z,hn,fun a r => ⟨a*f.leadingCoeff^r,?_⟩⟩
  conv_lhs => rw [hs]
  rw [mul_pow,mul_pow,← map_pow,← mul_assoc,← map_mul,← pow_mul,← map_pow,← pow_mul,
    Nat.mul_comm k,Nat.mul_comm i]

end J2.CoverTilt
