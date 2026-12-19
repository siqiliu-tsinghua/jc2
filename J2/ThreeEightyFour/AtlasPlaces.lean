module

public import J2.ThreeEightyFour.AtlasOrbitMap

/-! # The distinguished orbits of multiplicities four and two -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

structure Places (f L : K[X]) (z v : K) : Prop where
  zn : z ≠ 0
  vn : v ≠ 0
  diff : z^4 ≠ v^4
  heavy : f.rootMultiplicity z = 4
  light : f.rootMultiplicity v = 2
  shape : L = (X-C (z^4))^4*(X-C (v^4))^2

open scoped Classical

omit [CharZero K] in
theorem orbit_place (ho : Orbits f L 4 0) (hk : k ∈ Opposite.masses L) :
    ∃ z : K, z ≠ 0 ∧ L.rootMultiplicity (z^4) = k := by
  obtain ⟨a,ha,hk⟩ := (Opposite.masses_mem L).mp hk
  have hn : a ≠ 0 := by
    intro he
    rw [he,Multiset.mem_toFinset,Polynomial.mem_roots ho.ne] at ha
    exact ho.nz ha
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  exact ⟨z,fun h => hn (by rw [← hz,h]; simp),by rw [hz,hk]⟩

theorem Stage.places (h : Stage P Q f L J [4,2]) : ∃ z v, Places f L z v := by
  obtain ⟨z,hz,ht⟩ := orbit_place h.orbit (by rw [h.orders]; decide : 4 ∈ _)
  obtain ⟨v,hv,hd⟩ := orbit_place h.orbit (by rw [h.orders]; decide : 2 ∈ _)
  have he : z^4 ≠ v^4 := by intro e; rw [e,hd] at ht; contradiction
  refine ⟨z,v,hz,hv,he,(h.orbit.order hz).trans ht,(h.orbit.order hv).trans hd,?_⟩
  have hf := h.monic
  rw [Monic,h.orbit.split,pow_zero,one_mul,leadingCoeff_expand h.orbit.pp] at hf
  have hl : L.natDegree = 6 := by rw [← Opposite.masses_total,h.orders]; rfl
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he))
  have h₁ := pow_rootMultiplicity_dvd L (z^4)
  have h₂ := pow_rootMultiplicity_dvd L (v^4)
  rw [ht] at h₁
  rw [hd] at h₂
  have hm := (monic_X_sub_C (z^4)).pow 4
  have hn := (monic_X_sub_C (v^4)).pow 2
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.mul hn) hf
    (hc.pow.mul_dvd h₁ h₂) (by rw [hl,natDegree_mul hm.ne_zero hn.ne_zero,natDegree_pow,natDegree_pow,
      natDegree_X_sub_C,natDegree_X_sub_C])

end J2.ThreeEightyFour.Atlas
