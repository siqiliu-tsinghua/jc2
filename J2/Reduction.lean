module

public import J2.Proportional
public import J2.Triangular

/-! # Minimal counterexamples and elementary reductions

The reduction is in lexicographic order on (larger degree, smaller degree).
In particular, if the two degrees are equal, one shear may leave the maximum
unchanged and must genuinely decrease the second entry.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

variable {K : Type*} [Field K] {P Q : Plane K}

structure MinBad (P Q : Plane K) : Prop where
  keller : Keller P Q
  bad : ¬ IsAuto P Q
  ordered : P.totalDegree ≤ Q.totalDegree
  smaller : ∀ U V : Plane K, Keller U V →
    (max U.totalDegree V.totalDegree < Q.totalDegree ∨
      max U.totalDegree V.totalDegree = Q.totalDegree ∧
      min U.totalDegree V.totalDegree < P.totalDegree) → IsAuto U V

def BadDegrees (K : Type*) [Field K] (d m : ℕ) : Prop :=
  ∃ P Q : Plane K, Keller P Q ∧ ¬ IsAuto P Q ∧ P.totalDegree = m ∧ Q.totalDegree = d

theorem badDegrees_sort (h : Keller P Q) (hn : ¬ IsAuto P Q) :
    BadDegrees K (max P.totalDegree Q.totalDegree) (min P.totalDegree Q.totalDegree) := by
  rcases le_total P.totalDegree Q.totalDegree with hp | hq
  · exact ⟨P, Q, h, hn, (min_eq_left hp).symm, (max_eq_right hp).symm⟩
  · exact ⟨Q, P, h.swap, fun h' => hn ((isAuto_swap P Q).mp h'),
      (min_eq_right hq).symm, (max_eq_left hq).symm⟩

theorem exists_minBad {D : ℕ} (h : ¬ JC₂ D K) :
    ∃ P Q : Plane K, MinBad P Q ∧ Q.totalDegree ≤ D := by
  unfold JC₂ at h
  push Not at h
  obtain ⟨U, V, hD, hk, hn⟩ := h
  let S : Set (ℕ × ℕ) := {d | d.2 ≤ d.1 ∧ d.1 ≤ D ∧ BadDegrees K d.1 d.2}
  have hnemp : S.Nonempty :=
    ⟨(max U.totalDegree V.totalDegree, min U.totalDegree V.totalDegree),
      min_le_max, hD, badDegrees_sort hk hn⟩
  have wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  obtain ⟨⟨d, m⟩, hs, hmin⟩ := wf.has_min S hnemp
  obtain ⟨ho, hd, P, Q, hJ, hbad, hP, hQ⟩ :
    m ≤ d ∧ d ≤ D ∧ BadDegrees K d m := hs
  subst m d
  refine ⟨P, Q, ⟨hJ, hbad, ho, ?_⟩, hd⟩
  intro F G hj hlt
  by_contra hbad'
  apply hmin (max F.totalDegree G.totalDegree, min F.totalDegree G.totalDegree)
    ⟨min_le_max, by dsimp; omega, badDegrees_sort hj hbad'⟩
  exact Prod.lex_iff.mpr hlt

theorem jc2_of_no_minBad {D : ℕ}
    (h : ∀ P Q : Plane K, MinBad P Q → Q.totalDegree ≤ D → False) : JC₂ D K := by
  by_contra he
  obtain ⟨P, Q, hm, hd⟩ := exists_minBad he
  exact h P Q hm hd

variable [CharZero K]

theorem MinBad.one_lt_left (h : MinBad P Q) : 1 < P.totalDegree :=
  lt_of_not_ge fun hp => h.bad (h.keller.of_linear_left hp)

theorem MinBad.one_lt_right (h : MinBad P Q) : 1 < Q.totalDegree :=
  h.one_lt_left.trans_le h.ordered

/-- Explicit degree reduction for a divisible pair, including equal degrees. -/
theorem Keller.shear_drop (h : Keller P Q) (hp : 1 < P.totalDegree)
    (hq : 1 < Q.totalDegree) {n : ℕ} (hd : Q.totalDegree = P.totalDegree * n) :
    ∃ c : K, c ≠ 0 ∧ (Q - C c * P ^ n).totalDegree < Q.totalDegree := by
  have pn : P ≠ 0 := fun hz => by simp [hz] at hp
  have qn : Q ≠ 0 := fun hz => by simp [hz] at hq
  have ht := top_ordinary pn
  have hu := top_ordinary qn
  have hj := h.face_jac_zero ht.bound hu.bound (by simp [ordinary]; omega)
  have hh := (homogeneous_face ordinary P.totalDegree P).pow n
  have e : n • (P.totalDegree : ℤ) = (Q.totalDegree : ℤ) := by
    rw [hd, Nat.cast_mul, nsmul_eq_mul, mul_comm]
  rw [e] at hh
  obtain ⟨c, hc, he⟩ := proportional_of_jac_zero hh
    (homogeneous_face ordinary Q.totalDegree Q) (by omega) (pow_ne_zero _ ht.ne) hu.ne
    (by rw [jac_pow_left, hj, mul_zero])
  have en : (n : ℤ) * P.totalDegree = Q.totalDegree := by simpa using e
  have hb := ht.bound.pow n
  rw [en] at hb
  have hf := ht.bound.face_pow n
  rw [en] at hf
  have hz : face ordinary Q.totalDegree (Q - C c * P ^ n) = 0 := by
    rw [map_sub, sub_eq_zero]
    rw [show face ordinary Q.totalDegree (C c * P ^ n) =
      C c * face ordinary Q.totalDegree (P ^ n) from
        weightedHomogeneousComponent_C_mul _ _ _, hf]
    exact he
  have drop := (hu.bound.sub (hb.C_mul c)).drop hz
  have hd' : Bound ordinary (Q - C c * P ^ n) ((Q.totalDegree - 1 : ℕ) : ℤ) :=
    drop.mono (by omega)
  exact ⟨c, hc, hd'.totalDegree_le.trans_lt (by omega)⟩

theorem MinBad.not_dvd (h : MinBad P Q) : ¬ P.totalDegree ∣ Q.totalDegree := by
  rintro ⟨n, hn⟩
  obtain ⟨c, _, hc⟩ := h.keller.shear_drop h.one_lt_left h.one_lt_right hn
  apply h.bad
  rw [← isAuto_shear_iff P Q c n]
  have := h.ordered
  exact h.smaller _ _ (h.keller.shear c n) (by omega)

theorem MinBad.lt (h : MinBad P Q) : P.totalDegree < Q.totalDegree :=
  lt_of_le_of_ne h.ordered fun he => h.not_dvd (he ▸ dvd_refl _)

theorem jc2_le_2 (K : Type*) [Field K] [CharZero K] : JC₂ 2 K := by
  apply jc2_of_no_minBad
  intro P Q h hd
  have := h.one_lt_left
  have := h.lt
  omega

end J2
