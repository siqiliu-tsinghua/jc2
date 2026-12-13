module

public import J2.GD.Positive.Single
public import J2.GD.Jet.Equal

/-! # Normalization for the position tests at a polynomial face -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {m n p d e j : ℕ} {f S L κ : Polynomial K} {c z : K}

def unitLeading (f : Polynomial K) := f*C f.leadingCoeff⁻¹

theorem unit_monic (h : f ≠ 0) : (unitLeading f).Monic := monic_mul_leadingCoeff_inv h

theorem unit_degree (h : f ≠ 0) : (unitLeading f).natDegree = f.natDegree :=
  natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr h))

theorem unit_order (h : f ≠ 0) (a : K) :
    (unitLeading f).rootMultiplicity a = f.rootMultiplicity a := by
  rw [unitLeading,rootMultiplicity_mul
    (mul_ne_zero h (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr h)))),
    rootMultiplicity_C,add_zero]

theorem unit_clock (h : Clock m n f S c) : Clock m n (unitLeading f) S c := by
  refine ⟨h.pos,h.den,(unit_monic h.nz).ne_zero,h.source,?_⟩
  rw [unitLeading,derivative_mul,derivative_C]
  linear_combination C f.leadingCoeff⁻¹*h.eqn

theorem Supported.unit (h : Supported p d f) : Supported p d (unitLeading f) := by
  intro i hi
  rw [unitLeading,coeff_mul_C] at hi
  exact h i (left_ne_zero_of_mul hi)

theorem Supported.orbits (h : Supported p d f) (hp : 0 < p) (hf : f ≠ 0) :
    ∃ L, Orbits f L p (f.rootMultiplicity 0) := by
  obtain ⟨G,hg,h₀⟩ := order_factor hf 0
  rw [map_zero,sub_zero] at hg
  let e := f.rootMultiplicity 0
  have he : f.coeff e ≠ 0 := by
    change f.coeff (f.rootMultiplicity 0) ≠ 0
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X]
    exact coeff_natTrailingDegree_ne_zero.mpr hf
  have hG : G = expand K p (contract p G) := by
    ext i
    rw [coeff_expand hp,coeff_contract hp.ne']
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd]
    by_contra hi
    have hv : f.coeff (i+e) ≠ 0 := by
      conv_lhs => arg 1; rw [hg]
      rw [coeff_X_pow_mul]; exact hi
    apply hd
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' e
      (by rw [zero_add]; exact (h _ hv).trans (h _ he).symm))
  refine ⟨contract p G,hp,?_,by rw [← hG]; exact hg⟩
  rw [hG,expand_eval,zero_pow hp.ne'] at h₀
  exact h₀

/-- The complete finite position test for a genuine rotating face. -/
structure Positions (m n p j e : ℕ) (f L κ : Polynomial K) : Prop where
  symm : 1 < p
  index : 0 < j
  degree : 0 < L.natDegree
  monic : L.Monic
  orbits : Orbits (unitLeading f) L p e
  part : OrbitPart m n p j (unitLeading f) κ
  pass : ∃ t : K, t ≠ 0 ∧ κ %ₘ rad L = C t
  count : L.roots.toFinset.card ≤ j
  moments : L.roots.toFinset.card = j → Moments m n j L ∧ κ.eval 0 ≠ (rad L).eval 0

variable [CharZero K] [IsAlgClosed K]

theorem positions (h : Clock m n f S c) (hs : Supported p d f) (hp : 1 < p)
    (hn : f.rootMultiplicity 0 < f.natDegree) :
    ∃ (j : ℕ) (L κ : Polynomial K), m*f.natDegree = n*(1+p*j) ∧
      Positions m n p j (f.rootMultiplicity 0) f L κ := by
  have hp' : 0 < p := by omega
  obtain ⟨L,ho⟩ := hs.unit.orbits hp' (unit_monic h.nz).ne_zero
  rw [unit_order h.nz] at ho
  have hd := ho.total
  rw [unit_degree h.nz] at hd
  have hl : 0 < L.natDegree := by
    by_contra! h₀; rw [Nat.eq_zero_of_le_zero h₀,mul_zero,add_zero] at hd; omega
  have hm : L.Monic := by
    have hh := unit_monic h.nz
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand hp'] at hh
    exact hh
  have he := unit_clock h
  obtain ⟨j,hj,hr⟩ := orbit_ratio ho hp hl he
  obtain ⟨κ,hκ⟩ := orbit_part_exists ho hp hl h.den hr
  rw [unit_degree h.nz] at hr
  exact ⟨j,L,κ,hr,hp,hj,hl,hm,ho,hκ,
    (hκ.remainder ho hp hl hj h.pos h.source).mp ⟨S,he⟩,hκ.count ho hp hl hj he,
    fun ht => (hκ.moment_test ho hp hl hm ht h.pos h.source).mp ⟨S,he⟩⟩

end J2.GD
