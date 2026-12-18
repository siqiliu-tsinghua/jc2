module

public import J2.Seven360.Double.Clock
public import J2.Seven360.Double.Twelve

/-! # All large orbits in the finite chart -/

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


open GD

structure Spectrum (P Q : Plane K) (a : K) : Prop where
  src : Source P Q 8 12 (-1)
  nonzero : a ≠ 0
  zero : (border P).rootMultiplicity 0 = 4 ∨
    ((border P).rootMultiplicity 0 = 10 ∧ Bound (inward 1 2) P (-10))
  others : ∀ z : K, z ≠ 0 →
    (border P).rootMultiplicity z ≤ 2 ∨
    z^3 = a ∧ (border P).rootMultiplicity z = 8 ∨
    z^3 = 4*a ∧ (border P).rootMultiplicity z = 4

theorem two_orbits (h : Orbits f M 3 i) (hd : M.natDegree ≤ 12)
    (ht : i+3*M.natDegree = 40)
    (hz : z ≠ 0) (hw : w ≠ 0) (hne : z^3 ≠ w^3)
    (hk : f.rootMultiplicity z = 8) (hl : 4 ≤ f.rootMultiplicity w)
    (hn : Negative 1 8 f A B a) :
    w^3 = 4*z^3 ∧ f.rootMultiplicity w = 4 := by
  rw [h.order hz] at hk
  rw [h.order hw] at hl ⊢
  have hle := Cover.two_orders h.ne hne
  have he : i = 4 := by omega
  subst i
  let D := (X-C (z^3))^8*(X-C (w^3))^4
  have hd' : D ≠ 0 := mul_ne_zero (pow_ne_zero 8 (X_sub_C_ne_zero _))
    (pow_ne_zero 4 (X_sub_C_ne_zero _))
  have hf : D.natDegree = 12 := by
    rw [show D = _ from rfl,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_pow,natDegree_pow,
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hv : D ∣ M := by
    have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    apply (hc.pow).mul_dvd
    · rw [← hk];exact pow_rootMultiplicity_dvd ..
    exact (pow_dvd_pow _ hl).trans (pow_rootMultiplicity_dvd ..)
  obtain ⟨c,hc,hc'⟩ := scalar_dvd hd' h.ne hv (by omega)
  refine ⟨second_orbit (pow_ne_zero 3 hw) hc ?_ hn,by omega⟩
  rw [h.split,hc']
  simp only [D,map_mul,map_pow,map_sub,expand_C,expand_X]
  ring

theorem outer_spectrum (h : Orbits (border P) M 3 i) (hd : M.natDegree ≤ 12)
    (hf : (border P).natDegree = 40)
    (he : ∀ z, 2 ∣ (border P).rootMultiplicity z)
    (ho : (border P).rootMultiplicity 0 = 4 ∨
      ((border P).rootMultiplicity 0 = 10 ∧ Bound (inward 1 2) P (-10)))
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^21) (hn : J ≠ 0) :
    ∃ a, Spectrum P Q a := by
  have ht : ∀ z : K, z ≠ 0 → (border P).rootMultiplicity z ≤ 12 := by
    intro z hz;rw [h.order hz];exact (order_le_degree ..).trans hd
  obtain ⟨N,D,hg,_⟩ := (layer_border (P := P) rfl h.full_ne 8).negative
    (by decide) (by decide) (by omega) hn hj (by decide)
  change Negative 1 8 (border P) N D _ at hg
  obtain ⟨v,hv,hm⟩ := hg.integral (fun z => by
    by_cases hz : z = 0
    · subst z;omega
    have := ht z hz;omega)
  have hv' : v ≠ 0 := by rintro rfl;omega
  have hh : (border P).rootMultiplicity v = 8 := by have := ht v hv';omega
  refine ⟨v^3,⟨J,hj⟩,pow_ne_zero 3 hv',ho,?_⟩
  intro z hz
  by_cases h₀ : z^3 = v^3
  · exact .inr (.inl ⟨h₀,by rw [h.order hz,h₀,← h.order hv',hh]⟩)
  by_cases h₁ : (border P).rootMultiplicity z ≤ 2
  · exact .inl h₁
  exact .inr (.inr (two_orbits h hd (h.total.symm.trans hf)
    hv' hz (Ne.symm h₀) hh (by have := he z;omega) hg))

end Double

end J2.Seven360
