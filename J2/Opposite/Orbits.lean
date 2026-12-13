module

public import J2.Opposite.Step
public import J2.Local.Orbit
public import J2.Univariate.Orbits

/-! # One polynomial for the nonzero orbits of the reverse edge -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Opposite

variable {K : Type*} [Field K] {P Q H F : Plane K} {z c : K}
  {r s A B g M b p k w u v D C₀ t e : ℕ} {f L : Polynomial K}

theorem Edge.orbits (h : Edge P Q H r s A B p k w c) :
    ∃ L, Orbits (row H) L p ((row H).rootMultiplicity 0) := by
  obtain ⟨G,hG,h₀⟩ := order_factor h.ne 0
  rw [map_zero,sub_zero] at hG
  have hn : G ≠ 0 := fun hz => h₀ (by rw [hz,eval_zero])
  have he : G = expand K p (contract p G) := by
    ext n
    rw [coeff_expand h.pp,coeff_contract h.pp.ne']
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd]
    by_contra hne
    let e := (row H).rootMultiplicity 0
    have hi : (row H).coeff e ≠ 0 := by
      unfold e; rw [row_order_zero]; exact coeff_natTrailingDegree_ne_zero.mpr h.ne
    have hj : (row H).coeff (n+e) ≠ 0 := by
      conv_lhs => arg 1; rw [hG]
      rw [coeff_X_pow_mul]
      exact hne
    obtain ⟨j,hj⟩ := mixed_steps h.primitive h.pp (h.pp.trans h.slope) h.homogeneous hi hj
      (Nat.le_add_left e n)
    exact hd ⟨j,by omega⟩
  refine ⟨contract p G,h.pp,?_,by rw [← he]; exact hG⟩
  have hh := congrArg (eval 0) he
  rw [expand_eval,zero_pow h.pp.ne'] at hh
  exact hh ▸ h₀

variable [CharZero K] [IsAlgClosed K]

theorem Edge.representative (h : Edge P Q H r s A B p k w c)
    (b₀ : Branch P Q F z g r s M b u v D C₀ t)
    (o : Orbits (row H) L p e) (a : K) :
    D ∣ C₀*L.rootMultiplicity a := by
  by_cases ha : a = 0
  · rw [ha,rootMultiplicity_eq_zero o.nz,mul_zero]; exact dvd_zero _
  obtain ⟨y,_,hy⟩ := o.realize a ha
  rw [← hy]
  exact h.step b₀ y

theorem Edge.orbit_mass (h : Edge P Q H r s A B p k w c)
    (b₀ : Branch P Q F z g r s M b u v D C₀ t)
    (o : Orbits (row H) L p e) :
    D ∣ C₀*L.natDegree := by
  have hd := mass_dvd (k := D) (pow_ne_zero C₀ o.ne) (fun y _ => by
    rw [order_pow o.ne]
    exact h.representative b₀ o y)
  rwa [natDegree_pow,order_pow o.ne,rootMultiplicity_eq_zero o.nz,mul_zero,Nat.sub_zero] at hd

end J2.Opposite
