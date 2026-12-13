module

public import J2.Cover.Mirror
public import J2.Poles.Double

/-! # The two possible orbit profiles at the full (21,7) crossing -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Cover

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {z a : K} {f L : Polynomial K} {r k p e : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem other_order (hf : f ≠ 0) (hz : f.rootMultiplicity z = k) (hne : a ≠ z) :
    f.rootMultiplicity a + k ≤ f.natDegree := by
  obtain ⟨T,hT,h₀⟩ := order_factor hf z
  have ht : T ≠ 0 := fun he => h₀ (by rw [he,eval_zero])
  rw [hz] at hT
  have hp := pow_ne_zero k (X_sub_C_ne_zero z)
  rw [hT,rootMultiplicity_mul (mul_ne_zero hp ht),
    rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hne]),zero_add,natDegree_mul hp ht,
    natDegree_pow,natDegree_X_sub_C,mul_one,add_comm]
  exact Nat.add_le_add_left (order_le_degree T a) k

omit [IsAlgClosed K] in
theorem Orbits.other_order (h : Orbits f L p e)
    (hz : f.rootMultiplicity z = k) (hz₀ : z ≠ 0)
    (ha : a ≠ 0) (hne : a^p ≠ z^p) :
    f.rootMultiplicity a + k ≤ L.natDegree := by
  rw [h.order hz₀] at hz
  rw [h.order ha]
  exact J2.other_order h.ne hz hne

namespace OneForty

theorem profile (h : Branch P Q H z 28 r 5 21 7 7 2 7 5 k)
    (hs : (r = 3 ∧ k = 2) ∨ (r = 2 ∧ k = 3)) :
    ∃ (U V : Plane K) (f L : Polynomial K) (J a : K),
      Data r 5 7 5 2 U V f J ∧ a ≠ 0 ∧ f.rootMultiplicity a = k ∧
      L.Monic ∧ L.natDegree = 3 ∧ Orbits f L 2 1 := by
  obtain ⟨U,V,J,hd⟩ := Cover.input h (by decide) rfl (by omega) (by decide) (by
    rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num <;> intros <;> omega)
  obtain ⟨L,κ,ho,hz,hm⟩ := h.support
  have hn : L.natDegree = 3 := by
    have hh := Opposite.masses_total L
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (Sieve.Edge.mk 21 7 7 2 7 5 2).positive 3 5 = [(0,[2,1])] by decide +kernel,
        List.mem_singleton,Prod.mk.injEq] at hm
      rw [← hh,hm.2]; rfl
    · rw [show (Sieve.Edge.mk 21 7 7 2 7 5 3).positive 2 5 = [(0,[3])] by decide +kernel,
        List.mem_singleton,Prod.mk.injEq] at hm
      rw [← hh,hm.2]; rfl
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z^7) (show 0 < 2 by decide)
  have ha₀ : a ≠ 0 := fun he => pow_ne_zero 7 h.root_ne (by rw [← ha,he]; norm_num)
  have hc := h.column_positions ho
  rw [hn] at hc
  exact ⟨U,V,_,L,J,a,hd,ha₀,by rw [hc.order ha₀,ha,hz],ho.monic,hn,hc⟩

omit [IsAlgClosed K] in
theorem triple (h : Orbits f L 2 1) (hm : L.Monic) (hd : L.natDegree = 3)
    (ha : a ≠ 0) (he : f.rootMultiplicity a = 3) :
    f = X*(X^2-C (a^2))^3 := by
  rw [h.order ha] at he
  have hh := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C (a^2)).pow 3)
    hm (by rw [← he]; exact pow_rootMultiplicity_dvd L _) (by rw [hd,natDegree_pow,natDegree_X_sub_C,mul_one])
  rw [h.split,hh,pow_one,map_pow,map_sub,expand_X,expand_C]

end OneForty
end J2
