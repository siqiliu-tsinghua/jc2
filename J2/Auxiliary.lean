module

public import J2.Clearing
public import J2.CommonPower

/-!
# Auxiliary polynomial on a face

Fix P and replace the other polynomial V by V^r - λP^s. The Jacobian need
no longer be a constant, but its leading form still commutes with that of P.
The defect in the Jacobian weight bound strictly decreases.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2
variable {K : Type*} [Field K] {w : Weight} {a b t : ℤ}
variable {P Q V : Plane K}

theorem face_C_mul {K : Type*} [CommRing K] (w : Weight) (a : ℤ) (c : K) (P : Plane K) :
    face w a (C c * P) = C c * face w a P :=
  weightedHomogeneousComponent_C_mul _ _ _

theorem nonzero_of_jac_ne (h : jac P Q ≠ 0) : Q ≠ 0 := by
  intro he
  exact h (by simp [he, jac])

variable [CharZero K]

theorem commuting_relation
    (hp : Top w P a) (hv : Top w V t) (ha : 0 < a)
    (hj : jac (face w a P) (face w t V) = 0) :
    ∃ (r s : ℕ) (c : K), 0 < r ∧ r * t = s * a ∧
      face w t V ^ r = C c * face w a P ^ s := by
  have ht := commuting_nonneg (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    hp.ne hv.ne ha hj
  rcases ht.eq_or_lt with he | hpos
  · subst t
    refine ⟨1, 0, (face w 0 V).coeff 0, by decide, by simp, ?_⟩
    rw [pow_zero, pow_one, mul_one]
    exact commuting_weight_zero (homogeneous_face _ _ _) (homogeneous_face _ _ _) hp.ne ha.ne' hj
  have he : t.toNat • a = a.toNat • t := by
    simp only [nsmul_eq_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hpos.le, mul_comm t]
  have hn : t.toNat • a ≠ 0 := by
    rw [nsmul_eq_mul, Int.toNat_of_nonneg hpos.le]
    exact (mul_pos hpos ha).ne'
  obtain ⟨c, _, hc⟩ := proportional_powers (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    hp.ne hv.ne hj he hn
  exact ⟨_, _, c, by omega, by simpa only [nsmul_eq_mul] using he.symm, hc⟩

theorem improve_defect (hp : Top w P a) (hv : Top w V t) (hb : Top w (jac P V) b)
    (ha : 0 < a) (hgap : b < a+t-w 0-w 1)
    (hj : jac (face w a P) (face w b (jac P V)) = 0) :
    ∃ (U : Plane K) (u d : ℤ), Top w U u ∧ Top w (jac P U) d ∧
      jac (face w a P) (face w d (jac P U)) = 0 ∧ u-d < t-b ∧
      ∃ (n : ℕ) (x : K), x ≠ 0 ∧ jac P U = C x * (V^n * jac P V) := by
  have hc : jac (face w a P) (face w t V) = 0 := by
    rw [← hp.bound.face_jac hv.bound]
    exact hb.bound.face_zero hgap
  obtain ⟨r,s,c,hr,he,hc'⟩ := commuting_relation hp hv ha hc
  let U := V^r - C c * P^s
  have hdrop : Bound w U (r*t-1) := by
    have hh := (hp.bound.pow s).C_mul c
    rw [← he] at hh
    apply ((hv.bound.pow r).sub hh).drop
    rw [map_sub, hv.bound.face_pow, face_C_mul, he, hp.bound.face_pow, hc', sub_self]
  have hJ : jac P U = C (r : K) * (V^(r-1) * jac P V) := by
    simp only [U, jac_sub_right, jac_C_mul_right, jac_pow_right, jac_self, mul_zero,
      sub_zero, map_natCast, mul_assoc]
  have hd : Top w (jac P U) ((↑(r-1):ℤ)*t+b) := by
    rw [hJ]
    exact ((hv.pow (r-1)).mul hb).C_mul (Nat.cast_ne_zero.mpr hr.ne')
  obtain ⟨u, hu⟩ := top_exists w (nonzero_of_jac_ne hd.nonzero)
  refine ⟨U, u, _, hu, hd, ?_, ?_,r-1,r,Nat.cast_ne_zero.mpr hr.ne',hJ⟩
  · rw [hJ, face_C_mul, (hv.bound.pow _).face_mul hb.bound, hv.bound.face_pow]
    rw [jac_C_mul_right, jac_mul_right, jac_pow_right, hc, hj]
    simp
  · have he' : (↑(r-1):ℤ)*t = (r:ℤ)*t - t := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_mul, one_mul]
    have := hu.le hdrop
    omega

/-- A homogeneous solution of the auxiliary bracket equation. -/
def HasAux (w : Weight) (A : Plane K) : Prop :=
  ∃ L : Plane K, IsWeightedHomogeneous w L (w 0 + w 1) ∧ jac A L = A

theorem aux_of_commuting (hp : Top w P a) (hv : Top w V t)
    (hb : Top w (jac P V) b) (ha : 0 < a) (hc : 0 ≤ w 0 + w 1)
    (hj : jac (face w a P) (face w b (jac P V)) = 0) : HasAux w (face w a P) := by
  induction hn : (a+t-w 0-w 1-b).toNat using Nat.strong_induction_on generalizing V t b with
  | h n ih =>
    have hle := hb.le (hp.bound.jac hv.bound)
    rcases hle.eq_or_lt with he | hgap
    · have hstop : jac (face w a P) (face w t V) = face w b (jac P V) := by
        rw [← hp.bound.face_jac hv.bound, he]
      exact polynomial_of_stop ha hc (by omega : b = a+t-(w 0+w 1)) hp.ne hv.ne hb.ne
        (homogeneous_face _ _ _) (homogeneous_face _ _ _) (homogeneous_face _ _ _) hstop hj
    · obtain ⟨U,u,d,hu,hd,hj',hlt,_⟩ := improve_defect hp hv hb ha hgap hj
      exact ih (a+u-w 0-w 1-d).toNat (by omega) hu hd hj' rfl

/-- This implication does not require minimality, or a second weight bound. -/
theorem Keller.aux (h : Keller P Q) (hp : Top w P a) (ha : 0 < a)
    (hc : 0 ≤ w 0 + w 1) : HasAux w (face w a P) := by
  obtain ⟨t,ht⟩ := top_exists w (nonzero_of_jac_ne h.jac_ne)
  obtain ⟨c,hn,hc'⟩ := h
  have hb : Top w (jac P Q) 0 := by rw [hc']; exact top_C w hn
  apply aux_of_commuting hp ht hb ha hc
  rw [hc', show face w 0 (C c : Plane K) = C c from
    (isWeightedHomogeneous_C w c).weightedHomogeneousComponent_same, jac_C_right]

omit [CharZero K] in
theorem HasAux.of_power {H : Plane K} {c : K} {r : ℕ}
    (h : HasAux w (C c * H^r)) (hn : H ≠ 0) (hc : c ≠ 0) (hr : 0 < r) :
    HasAux w H := by
  obtain ⟨L,hl,hj⟩ := h
  refine ⟨C (r : K) * L, ?_, ?_⟩
  · simpa using (isWeightedHomogeneous_C w (r : K)).mul hl
  · rw [jac_C_mul_left, jac_pow_left] at hj
    replace hj := mul_left_cancel₀ ((map_ne_zero_iff C (C_injective _ _)).mpr hc) hj
    rw [jac_C_mul_right, map_natCast]
    apply mul_left_cancel₀ (pow_ne_zero (r-1) hn)
    calc
      _ = (r : Plane K) * H^(r-1) * jac H L := by ring
      _ = H^r := hj
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hr]

theorem HasAux.with_dvd (h : HasAux w P) (hP : IsWeightedHomogeneous w P a)
    (hp : P ≠ 0) (hc : w 0 + w 1 ≠ 0) :
    ∃ L : Plane K, IsWeightedHomogeneous w L (w 0+w 1) ∧ jac P L = P ∧ P ∣ L^P.totalDegree := by
  obtain ⟨L,hl,hj⟩ := h
  exact ⟨L,hl,hj,(clearsLog_of_eigen hP hl hc hj).dvd_pow hp⟩

end J2
