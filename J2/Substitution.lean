module

public import J2.Monomial

/-! # Filtered changes of variables -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

def dir (a b : ℤ) : Weight := fun i => if i = 0 then a else b

@[simp] theorem dir_zero (a b : ℤ) : dir a b 0 = a := rfl
@[simp] theorem dir_one (a b : ℤ) : dir a b 1 = b := rfl
theorem wt_dir (a b : ℤ) (m : Exponent) :
    wt (dir a b) m = m 0 * a + m 1 * b := wt_pair _ _

section

variable {K : Type*} [CommRing K] {w v : Weight} {a b : ℤ} {U V P : Plane K}

theorem bound_x (K : Type*) [CommRing K] (w : Weight) :
    Bound w (x K) (w 0) := bound_of_homogeneous (isWeightedHomogeneous_X K w 0)

theorem bound_y (K : Type*) [CommRing K] (w : Weight) :
    Bound w (y K) (w 1) := bound_of_homogeneous (isWeightedHomogeneous_X K w 1)

theorem bound_sum {ι : Type*} {s : Finset ι} {f : ι → Plane K}
    (h : ∀ i ∈ s, Bound w (f i) a) : Bound w (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bound_zero _ _
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Bound.subst (hp : Bound v P a) (hu : Bound w U (v 0)) (hv : Bound w V (v 1)) :
    Bound w (J2.subst U V P) a := by
  rw [P.as_sum, map_sum]
  apply bound_sum
  intro m hm
  rw [monomial_pair, map_mul, map_mul, map_pow, map_pow, subst_C, subst_x, subst_y]
  have h := hp m hm
  rw [wt_pair] at h
  exact (((hu.pow _).mul (hv.pow _)).C_mul _).mono h

theorem face_subst_homogeneous (hp : IsWeightedHomogeneous v P a)
    (hu : Bound w U (v 0)) (hv : Bound w V (v 1)) :
    face w a (subst U V P) = subst (face w (v 0) U) (face w (v 1) V) P := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | monomial m c hm =>
    change wt v m = a at hm
    rw [← hm, wt_pair, monomial_pair]
    simp only [map_mul, map_pow, subst_C, subst_x, subst_y]
    rw [face_C_mul, (hu.pow _).face_mul (hv.pow _), hu.face_pow, hv.face_pow]

theorem Bound.face_subst (hp : Bound v P a) (hu : Bound w U (v 0)) (hv : Bound w V (v 1)) :
    face w a (J2.subst U V P) =
      J2.subst (face w (v 0) U) (face w (v 1) V) (face v a P) := by
  have h : face w a (J2.subst U V (P - face v a P)) = 0 :=
    (hp.remainder.subst hu hv).face_zero (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.trans (face_subst_homogeneous (homogeneous_face _ _ _) hu hv)

theorem homogeneous_subst (hp : IsWeightedHomogeneous v P a)
    (hu : IsWeightedHomogeneous w U (v 0)) (hv : IsWeightedHomogeneous w V (v 1)) :
    IsWeightedHomogeneous w (subst U V P) a := by
  have h := face_subst_homogeneous hp (bound_of_homogeneous hu) (bound_of_homogeneous hv)
  rw [show face w (v 0) U = U from hu.weightedHomogeneousComponent_same,
    show face w (v 1) V = V from hv.weightedHomogeneousComponent_same] at h
  exact h ▸ homogeneous_face w a (subst U V P)

theorem Top.subst [IsDomain K] (hp : Top v P a)
    (hu : IsWeightedHomogeneous w U (v 0)) (hv : IsWeightedHomogeneous w V (v 1))
    (hinj : IsAuto U V) : Top w (J2.subst U V P) a := by
  have bu := bound_of_homogeneous hu
  have bv := bound_of_homogeneous hv
  refine ⟨hp.bound.subst bu bv, ?_⟩
  rw [hp.bound.face_subst bu bv,
    show face w (v 0) U = U from hu.weightedHomogeneousComponent_same,
    show face w (v 1) V = V from hv.weightedHomogeneousComponent_same]
  exact (map_ne_zero_iff _ hinj.1).mpr hp.ne

theorem Keller.id [Nontrivial K] : Keller (x K) (y K) := by
  exact ⟨1,one_ne_zero, by simp [y]⟩

end

variable {K : Type*} [Field K] [CharZero K] {U V P Q : Plane K}

theorem MinBad.degrees (h : MinBad P Q) (k : Keller U V) (hbad : ¬IsAuto U V)
    (hp : U.totalDegree ≤ P.totalDegree) (hq : V.totalDegree ≤ Q.totalDegree) :
    U.totalDegree = P.totalDegree ∧ V.totalDegree = Q.totalDegree := by
  have ho := h.lt
  by_contra hn
  exact hbad (h.smaller _ _ k (by omega))

theorem MinBad.change (h : MinBad P Q) (k : Keller U V) (ha : IsAuto U V)
    (hp : (subst U V P).totalDegree ≤ P.totalDegree)
    (hq : (subst U V Q).totalDegree ≤ Q.totalDegree) :
    MinBad (subst U V P) (subst U V Q) ∧
      (subst U V P).totalDegree = P.totalDegree ∧
      (subst U V Q).totalDegree = Q.totalDegree := by
  have hk := k.comp h.keller
  have hn := mt (ha.subst_iff P Q).mp h.bad
  obtain ⟨e,f⟩ := h.degrees hk hn hp hq
  refine ⟨⟨hk,hn,?_,?_⟩,e,f⟩
  · rw [e,f]; exact h.ordered
  · rw [e,f]; exact h.smaller

theorem MinBad.affine (h : MinBad P Q) (k : Keller U V)
    (hu : Bound ordinary U 1) (hv : Bound ordinary V 1) :
    MinBad (subst U V P) (subst U V Q) ∧
      (subst U V P).totalDegree = P.totalDegree ∧
      (subst U V Q).totalDegree = Q.totalDegree :=
  h.change k (k.of_linear_left (hu.totalDegree_le (d := 1)))
    ((ordinary_bound _).subst hu hv).totalDegree_le
    ((ordinary_bound _).subst hu hv).totalDegree_le

end J2
