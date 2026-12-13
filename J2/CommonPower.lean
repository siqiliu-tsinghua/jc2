module

public import J2.Factors
public import J2.Reduction

/-! # A common base for the two leading powers (§1.2) -/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

variable {K : Type*} [Field K] {w : Weight} {t : ℤ}
variable {P Q : Plane K} {r s : ℕ}

/-- The base is not required to be a primitive polynomial. -/
def CommonPower (w : Weight) (t : ℤ) (P Q : Plane K) (r s : ℕ) : Prop :=
  ∃ (H : Plane K) (c d : K), H ≠ 0 ∧ IsWeightedHomogeneous w H t ∧
    c ≠ 0 ∧ d ≠ 0 ∧ P = C c * H ^ r ∧ Q = C d * H ^ s

theorem CommonPower.symm (h : CommonPower w t P Q r s) :
    CommonPower w t Q P s r := by
  obtain ⟨H, c, d, hh, hw, hc, hd, e, f⟩ := h
  exact ⟨H, d, c, hh, hw, hd, hc, f, e⟩

theorem CommonPower.mul (h : CommonPower w t P Q r s) :
    CommonPower w t P (P * Q) r (r + s) := by
  obtain ⟨H, c, d, hh, hw, hc, hd, e, f⟩ := h
  exact ⟨H, c, c*d, hh, hw, hc, mul_ne_zero hc hd, e,
    by rw [e, f, map_mul, pow_add]; ring⟩

variable [CharZero K]

/-- Subtractive Euclidean algorithm on the two exponents. -/
theorem commonPower_of_jac_zero (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (hcop : Nat.Coprime r s) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hP : IsWeightedHomogeneous w P (r * t)) (hQ : IsWeightedHomogeneous w Q (s * t))
    (hj : jac P Q = 0) : CommonPower w t P Q r s := by
  induction hn : r+s using Nat.strong_induction_on generalizing P Q r s with
  | h n ih =>
    have step {F G : Plane K} {u v : ℕ} (hu : 0 < u) (huv : u < v)
        (hc : Nat.Coprime u v) (he : u + v = n) (hf : F ≠ 0) (hg : G ≠ 0)
        (hF : IsWeightedHomogeneous w F (u * t)) (hG : IsWeightedHomogeneous w G (v * t))
        (hfg : jac F G = 0) : CommonPower w t F G u v := by
      have hu' : (0 : ℤ) < u := by omega
      have hlt := mul_le_mul_of_nonneg_right (show (u : ℤ) ≤ v by omega) ht.le
      obtain ⟨T, rfl⟩ := commuting_dvd hF hG hf hg (mul_pos hu' ht) hlt hfg
      have htn := right_ne_zero_of_mul hg
      have hT := homogeneous_quotient hf htn hG hF
      rw [← sub_mul, ← Nat.cast_sub huv.le] at hT
      have hj' : jac F T = 0 := by
        rw [jac_mul_right, jac_self, mul_zero, add_zero] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hf
      have hprev := ih (u + (v-u)) (by omega) hu (show 0 < v-u by omega)
        ((Nat.coprime_sub_self_right huv.le).mpr hc) hf htn hF hT hj' rfl
      simpa only [Nat.add_sub_of_le huv.le] using hprev.mul
    rcases lt_trichotomy r s with he | he | he
    · exact step hr he hcop hn hp hq hP hQ hj
    · subst s
      have hr1 := (Nat.coprime_self r).mp hcop
      subst r
      simp only [Nat.cast_one, one_mul] at hP hQ
      obtain ⟨c, hc, he⟩ := proportional_of_jac_zero hP hQ ht.ne' hp hq hj
      exact ⟨P, 1, c, hp, hP, one_ne_zero, hc, by simp, by simpa using he⟩
    · exact (step hs he hcop.symm (by omega) hq hp hQ hP
        (by rw [jac_swap, hj, neg_zero])).symm

theorem Keller.commonPower (h : Keller P Q) (ht : 0 < t)
    (hr : 0 < r) (hs : 0 < s) (hcop : Nat.Coprime r s)
    (hp : Top w P (r * t)) (hq : Top w Q (s * t))
    (hgap : w 0 + w 1 < r * t + s * t) :
    CommonPower w t (face w (r * t) P) (face w (s * t) Q) r s :=
  commonPower_of_jac_zero ht hr hs hcop hp.ne hq.ne
    (homogeneous_face _ _ _) (homogeneous_face _ _ _) (h.face_jac_zero hp.bound hq.bound hgap)

/-- The coprime ratio, extracted only after ruling out divisibility. -/
structure DegreeData (m d g r s : ℕ) : Prop where
  gcd_eq : g = m.gcd d
  gpos : 0 < g
  coprime : Nat.Coprime r s
  one_lt : 1 < r
  lt : r < s
  left : m = r*g
  right : d = s*g

omit [CharZero K] in
theorem degreeData_exists {m d : ℕ} (hm : 0 < m) (hd : m ≤ d) (h : ¬ m ∣ d) :
    ∃ g r s, DegreeData m d g r s := by
  let g := m.gcd d
  let r := m/g
  let s := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hm
  have e : r*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  have f : s*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
  have hr : 1 < r := by
    by_contra! hh
    have h1 : r = 1 := by
      rcases Nat.eq_zero_or_pos r with hz | hp
      · rw [hz, zero_mul] at e
        omega
      omega
    rw [h1, one_mul] at e
    exact h (by rw [← e, ← f]; exact dvd_mul_left _ _)
  have hl : r < s := by
    have hlt : r*g < s*g := by
      rw [e, f]
      exact lt_of_le_of_ne hd fun he => h (he ▸ dvd_refl _)
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨g, r, s, rfl, hg, Nat.coprime_div_gcd_div_gcd hg, hr, hl, e.symm, f.symm⟩

theorem MinBad.data (h : MinBad P Q) :
    ∃ g r s, DegreeData P.totalDegree Q.totalDegree g r s :=
  degreeData_exists h.keller.pos_left h.ordered h.not_dvd

abbrev leading (P : Plane K) : Plane K := face ordinary P.totalDegree P

theorem MinBad.leading_common (h : MinBad P Q) {g r s : ℕ}
    (data : DegreeData P.totalDegree Q.totalDegree g r s) :
    CommonPower ordinary g (leading P) (leading Q) r s := by
  have hp := h.one_lt_left
  have hq := h.one_lt_right
  have pn : P ≠ 0 := fun hz => by simp [hz] at hp
  have qn : Q ≠ 0 := fun hz => by simp [hz] at hq
  have hP := top_ordinary pn
  have hQ := top_ordinary qn
  have hg : (0 : ℤ) < g := by exact_mod_cast data.gpos
  have hgap : (2 : ℤ) < (P.totalDegree : ℤ) + Q.totalDegree := by omega
  have hr := data.one_lt
  have hs := data.lt
  unfold leading
  rw [data.left, data.right, Nat.cast_mul, Nat.cast_mul] at hgap ⊢
  rw [data.left, Nat.cast_mul] at hP
  rw [data.right, Nat.cast_mul] at hQ
  exact h.keller.commonPower hg (by omega) (by omega) data.coprime hP hQ hgap

end J2
