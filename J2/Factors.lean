module

public import J2.Proportional
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Factorization and signed weights -/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

section
variable {K : Type*} [CommRing K] {P Q : Plane K} {w : Weight} {a b : ℤ}

@[simp] theorem wt_neg (w : Weight) (m : Exponent) : wt (-w) m = -wt w m := by
  simp [wt_pair]
  ring

theorem homogeneous_neg_iff :
    IsWeightedHomogeneous (-w) P (-a) ↔ IsWeightedHomogeneous w P a := by
  constructor
  · intro h m hm
    change wt w m = a
    have he : wt (-w) m = -a := h hm
    simpa using he
  · intro h m hm
    change wt (-w) m = -a
    rw [wt_neg, show wt w m = a from h hm]

theorem Top.realized (hp : Top w P a) : ∃ m ∈ P.support, wt w m = a := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp.ne
  rw [face, support_weightedHomogeneousComponent] at hm
  exact ⟨m, Finset.mem_filter.mp hm⟩

theorem Top.width (hp : Top w P a) (hl : Top (-w) P b) : 0 ≤ a + b := by
  obtain ⟨m, hm, he⟩ := hp.realized
  have hh := hl.bound m hm
  rw [wt_neg, he] at hh
  omega

theorem homogeneous_of_bounds (hp : Bound w P a) (hl : Bound (-w) P (-a)) :
    IsWeightedHomogeneous w P a := by
  intro m hm
  have h₁ := hp m (mem_support_iff.mpr hm)
  have h₂ := hl m (mem_support_iff.mpr hm)
  rw [wt_neg] at h₂
  change wt w m = a
  omega

/-- The weight widths of the two factors add, so a homogeneous product has
homogeneous factors. No positivity assumption on either coordinate weight. -/
theorem homogeneous_factors [IsDomain K] (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : IsWeightedHomogeneous w (P * Q) a) :
    ∃ b c : ℤ, b + c = a ∧ IsWeightedHomogeneous w P b ∧ IsWeightedHomogeneous w Q c := by
  obtain ⟨b, hb⟩ := top_exists w hp
  obtain ⟨c, hc⟩ := top_exists w hq
  obtain ⟨d, hd⟩ := top_exists (-w) hp
  obtain ⟨e, he⟩ := top_exists (-w) hq
  have h₁ := (hb.mul hc).unique (top_of_homogeneous h (mul_ne_zero hp hq))
  have h₂ := (hd.mul he).unique (top_of_homogeneous
    (homogeneous_neg_iff.mpr h) (mul_ne_zero hp hq))
  have h₃ := hb.width hd
  have h₄ := hc.width he
  exact ⟨b, c, h₁, homogeneous_of_bounds hb.bound (hd.bound.mono (by omega)),
    homogeneous_of_bounds hc.bound (he.bound.mono (by omega))⟩

theorem homogeneous_quotient [IsDomain K] (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : IsWeightedHomogeneous w (P * Q) a) (hP : IsWeightedHomogeneous w P b) :
    IsWeightedHomogeneous w Q (a-b) := by
  obtain ⟨c, d, he, hc, hd⟩ := homogeneous_factors hp hq h
  have := hc.inj_right hp hP
  rwa [show a-b = d by omega]

theorem Top.C_mul [IsDomain K] (hp : Top w P a) {c : K} (hc : c ≠ 0) :
    Top w (C c * P) a := by
  have hh := top_of_homogeneous (isWeightedHomogeneous_C (σ := Fin 2) w c)
    ((map_ne_zero_iff C (C_injective _ _)).mpr hc)
  simpa using hh.mul hp

theorem top_C [IsDomain K] (w : Weight) {c : K} (hc : c ≠ 0) :
    Top w (C c) 0 :=
  top_of_homogeneous (isWeightedHomogeneous_C w c)
    ((map_ne_zero_iff C (C_injective _ _)).mpr hc)

end

section
variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {w : Weight} {a b : ℤ}

theorem commuting_weight_zero (hP : IsWeightedHomogeneous w P a)
    (hQ : IsWeightedHomogeneous w Q 0) (hp : P ≠ 0) (ha : a ≠ 0) (h : jac P Q = 0) :
    Q = C (Q.coeff 0) := by
  have h' (i : Fin 2) : pderiv i Q = 0 := by
    have he := cross_of_jac_zero hP hQ h i
    rw [Int.cast_zero, zero_mul, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr ha) hp)
  exact eq_C_of_pderiv_zero (h' 0) (h' 1)

/-- A nonzero commuting form cannot have negative weight opposite a positive one. -/
theorem commuting_nonneg (hP : IsWeightedHomogeneous w P a)
    (hQ : IsWeightedHomogeneous w Q b) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : 0 < a) (h : jac P Q = 0) : 0 ≤ b := by
  by_contra! hb
  have he : (-b).toNat • a + a.toNat • b = 0 := by
    simp only [nsmul_eq_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (neg_nonneg.mpr hb.le)]
    ring
  have hH := (hP.pow (-b).toNat).mul (hQ.pow a.toNat)
  rw [he] at hH
  have hconst := commuting_weight_zero hP hH hp ha.ne'
    (by simp [jac_mul_right, jac_pow_right, h])
  have hdiv := dvd_mul_of_dvd_left
    (dvd_pow_self P (show (-b).toNat ≠ 0 by omega)) (Q ^ a.toNat)
  have hn := mul_ne_zero (pow_ne_zero (-b).toNat hp) (pow_ne_zero a.toNat hq)
  have hdeg := totalDegree_le_of_dvd_of_isDomain hdiv hn
  rw [hconst, totalDegree_C] at hdeg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have htop := top_of_homogeneous hP hp
  rw [hc] at htop
  exact ha.not_ge (htop.le (bound_C w _))

/-- Division in the Euclidean algorithm on positive weights. -/
theorem commuting_dvd (hP : IsWeightedHomogeneous w P a)
    (hQ : IsWeightedHomogeneous w Q b) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : 0 < a) (hab : a ≤ b) (h : jac P Q = 0) : P ∣ Q := by
  have hb := ha.trans_le hab
  have he : b.toNat • a = a.toNat • b := by
    simp only [nsmul_eq_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le, mul_comm b]
  have hn : b.toNat • a ≠ 0 := by
    rw [nsmul_eq_mul, Int.toNat_of_nonneg hb.le]
    exact (mul_pos hb ha).ne'
  obtain ⟨c, _, hc⟩ := proportional_powers hP hQ hp hq h he hn
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (show a.toNat ≠ 0 by omega)).mp
  rw [hc]
  exact dvd_mul_of_dvd_right (pow_dvd_pow P (by omega)) _

end
end J2
