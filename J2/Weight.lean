module

public import J2.Degree
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Integer weight filtrations on the plane

Using upper bounds separately from leading terms avoids a special value for
the weight of zero. A face can vanish, for example after differentiation.
-/

@[expose] public section
noncomputable section
open MvPolynomial
open scoped Pointwise

namespace J2

abbrev Weight := Fin 2 → ℤ

def wt (w : Weight) : Exponent →+ ℤ := Finsupp.weight w

theorem wt_pair (w : Weight) (m : Exponent) :
    wt w m = m 0 * w 0 + m 1 * w 1 := by
  simp [wt, Finsupp.weight_eq_sum, Fin.sum_univ_two]

@[simp] theorem wt_single (w : Weight) (i : Fin 2) :
    wt w (Finsupp.single i 1) = w i := by
  rw [wt, Finsupp.weight_single, one_smul]

def ordinary : Weight := fun _ => 1

@[simp] theorem wt_ordinary (m : Exponent) :
    wt ordinary m = ((Finsupp.degree m : ℕ) : ℤ) := by
  simp [wt_pair, ordinary, degree_pair]

variable {K : Type*} [CommRing K] {P Q : Plane K} {w : Weight} {a b : ℤ}

/-- Extract a prescribed weight, including for mixed signs. -/
abbrev face (w : Weight) (a : ℤ) : Plane K →ₗ[K] Plane K :=
  weightedHomogeneousComponent w a

theorem coeff_face (w : Weight) (a : ℤ) (P : Plane K) (m : Exponent) :
    (face w a P).coeff m = if wt w m = a then P.coeff m else 0 :=
  coeff_weightedHomogeneousComponent a P m

theorem homogeneous_face (w : Weight) (a : ℤ) (P : Plane K) :
    IsWeightedHomogeneous w (face w a P) a :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

def Bound (w : Weight) (P : Plane K) (a : ℤ) : Prop :=
  ∀ m ∈ P.support, wt w m ≤ a

structure Top (w : Weight) (P : Plane K) (a : ℤ) : Prop where
  bound : Bound w P a
  ne : face w a P ≠ 0

theorem Bound.mono (h : Bound w P a) (hab : a ≤ b) : Bound w P b :=
  fun m hm => (h m hm).trans hab

theorem bound_of_homogeneous (h : IsWeightedHomogeneous w P a) : Bound w P a :=
  fun _ hm => (h (mem_support_iff.mp hm)).le

theorem bound_zero (w : Weight) (a : ℤ) : Bound w (0 : Plane K) a := by
  intro m hm
  simp at hm

theorem bound_C (w : Weight) (c : K) : Bound w (C c) 0 :=
  bound_of_homogeneous (isWeightedHomogeneous_C w c)

theorem Bound.add (hp : Bound w P a) (hq : Bound w Q a) :
    Bound w (P + Q) a := by
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)

theorem Bound.sub (hp : Bound w P a) (hq : Bound w Q a) :
    Bound w (P - Q) a := by
  intro m hm
  exact (Finset.mem_union.mp (support_sub _ P Q hm)).elim (hp m) (hq m)

theorem Bound.mul (hp : Bound w P a) (hq : Bound w Q b) :
    Bound w (P * Q) (a + b) := by
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [map_add]
  exact add_le_add (hp u hu) (hq v hv)

theorem Bound.C_mul (hp : Bound w P a) (c : K) : Bound w (C c * P) a := by
  simpa using (bound_C w c).mul hp

theorem Bound.pow (hp : Bound w P a) (n : ℕ) : Bound w (P ^ n) (n * a) := by
  induction n with
  | zero =>
    simpa using (bound_of_homogeneous (isWeightedHomogeneous_one K w))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

theorem Bound.partial (hp : Bound w P a) (i : Fin 2) :
    Bound w (pderiv i P) (a - w i) := by
  intro m hm
  have h := hp _ (mem_of_pderiv hm)
  rw [map_add, wt_single] at h
  omega

theorem Bound.jac (hp : Bound w P a) (hq : Bound w Q b) :
    Bound w (J2.jac P Q) (a + b - w 0 - w 1) :=
  (((hp.partial 0).mul (hq.partial 1)).mono (by omega)).sub
    (((hp.partial 1).mul (hq.partial 0)).mono (by omega))

theorem Bound.face_zero (hp : Bound w P a) (h : a < b) : face w b P = 0 :=
  weightedHomogeneousComponent_eq_zero' b P fun m hm => ne_of_lt ((hp m hm).trans_lt h)

theorem Bound.drop (hp : Bound w P a) (h : face w a P = 0) :
    Bound w P (a - 1) := by
  intro m hm
  have hh := hp m hm
  have hn : wt w m ≠ a := by
    intro he
    have hcoeff := coeff_face w a P m
    rw [h, ite_eq_left he] at hcoeff
    exact mem_support_iff.mp hm hcoeff.symm
  omega

theorem Bound.remainder (hp : Bound w P a) : Bound w (P - face w a P) (a - 1) := by
  apply (hp.sub (bound_of_homogeneous (homogeneous_face w a P))).drop
  rw [map_sub, (homogeneous_face w a P).weightedHomogeneousComponent_same, sub_self]

theorem Bound.face_mul (hp : Bound w P a) (hq : Bound w Q b) :
    face w (a + b) (P * Q) = face w a P * face w b Q := by
  have h := hp.remainder.mul hq
  have k := (bound_of_homogeneous (homogeneous_face w a P)).mul hq.remainder
  have h₁ : face w (a + b) ((P - face w a P) * Q) = 0 := h.face_zero (by omega)
  have h₂ : face w (a + b) (face w a P * (Q - face w b Q)) = 0 :=
    k.face_zero (by omega)
  rw [sub_mul, map_sub, sub_eq_zero] at h₁
  rw [mul_sub, map_sub, sub_eq_zero] at h₂
  exact h₁.trans (h₂.trans
    ((homogeneous_face w a P).mul (homogeneous_face w b Q)).weightedHomogeneousComponent_same)

theorem Bound.face_pow (hp : Bound w P a) (n : ℕ) :
    face w (n * a) (P ^ n) = face w a P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact (isWeightedHomogeneous_one K w).weightedHomogeneousComponent_same
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul, (hp.pow n).face_mul hp, ih]

theorem face_partial (w : Weight) (a : ℤ) (P : Plane K) (i : Fin 2) :
    face w (a - w i) (pderiv i P) = pderiv i (face w a P) := by
  ext m
  rw [coeff_face, coeff_pderiv, coeff_pderiv, coeff_face, map_add (wt w), wt_single, ite_mul,
    zero_mul]
  simp only [eq_sub_iff_add_eq]

theorem Bound.face_jac (hp : Bound w P a) (hq : Bound w Q b) :
    face w (a + b - w 0 - w 1) (J2.jac P Q) = J2.jac (face w a P) (face w b Q) := by
  have h₁ := (hp.partial 0).face_mul (hq.partial 1)
  have h₂ := (hp.partial 1).face_mul (hq.partial 0)
  rw [show a - w 0 + (b - w 1) = a + b - w 0 - w 1 by omega] at h₁
  rw [show a - w 1 + (b - w 0) = a + b - w 0 - w 1 by omega] at h₂
  rw [J2.jac, map_sub, h₁, h₂, face_partial, face_partial, face_partial, face_partial]
  rfl

theorem Keller.face_jac_zero (h : Keller P Q) (hp : Bound w P a) (hq : Bound w Q b)
    (hgap : w 0 + w 1 < a + b) : jac (face w a P) (face w b Q) = 0 := by
  obtain ⟨c, _, hj⟩ := h
  rw [← hp.face_jac hq, hj]
  exact (bound_C w c).face_zero (by omega)

theorem top_of_homogeneous (h : IsWeightedHomogeneous w P a) (hp : P ≠ 0) :
    Top w P a :=
  ⟨bound_of_homogeneous h, by rwa [show face w a P = P from h.weightedHomogeneousComponent_same]⟩

theorem Top.nonzero (h : Top w P a) : P ≠ 0 :=
  fun hz => h.ne (by rw [hz, map_zero])

theorem Top.le (h : Top w P a) (h' : Bound w P b) : a ≤ b :=
  le_of_not_gt fun he => h.ne (h'.face_zero he)

theorem Top.unique (h : Top w P a) (h' : Top w P b) : a = b :=
  (h.le h'.bound).antisymm (h'.le h.bound)

theorem top_exists (w : Weight) (hp : P ≠ 0) : ∃ a, Top w P a := by
  obtain ⟨m, hm, he⟩ := Finset.exists_max_image _ (wt w) (support_nonempty.mpr hp)
  refine ⟨wt w m, he, ?_⟩
  intro hz
  have hc := coeff_face w (wt w m) P m
  rw [hz, ite_eq_left rfl] at hc
  exact mem_support_iff.mp hm hc.symm

theorem Top.mul [IsDomain K] (hp : Top w P a) (hq : Top w Q b) : Top w (P * Q) (a+b) :=
  ⟨hp.bound.mul hq.bound, by rw [hp.bound.face_mul hq.bound]; exact mul_ne_zero hp.ne hq.ne⟩

theorem Top.pow [IsDomain K] (hp : Top w P a) (n : ℕ) : Top w (P ^ n) (n*a) :=
  ⟨hp.bound.pow n, by rw [hp.bound.face_pow n]; exact pow_ne_zero n hp.ne⟩

theorem ordinary_bound (P : Plane K) : Bound ordinary P P.totalDegree := by
  intro m hm
  rw [wt_ordinary]
  exact Int.ofNat_le.mpr (degree_mem hm)

theorem Bound.totalDegree_le {d : ℕ} (h : Bound ordinary P d) : P.totalDegree ≤ d := by
  refine degree_bound fun m hm => ?_
  have h' := h m hm
  rw [wt_ordinary] at h'
  exact Int.ofNat_le.mp h'

theorem top_ordinary (hp : P ≠ 0) : Top ordinary P P.totalDegree := by
  obtain ⟨a, ha⟩ := top_exists ordinary hp
  have he : a = (P.totalDegree : ℤ) := by
    apply le_antisymm (ha.le (ordinary_bound P))
    have hn : 0 ≤ a := by
      obtain ⟨m, hm⟩ := support_nonempty.mpr hp
      have h := ha.bound m hm
      rw [wt_ordinary] at h
      omega
    have h' : Bound ordinary P (a.toNat : ℤ) := ha.bound.mono (by omega)
    have := h'.totalDegree_le
    omega
  rwa [← he]

end J2
