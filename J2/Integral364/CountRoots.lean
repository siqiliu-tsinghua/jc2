module

public import J2.Integral364.Double

/-! # The degree sixteen difference cannot hold all reduced clusters -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem separate_bound (ha : A ≠ 0) (he : a ≠ b) :
    A.rootMultiplicity a + A.rootMultiplicity b ≤ A.natDegree := by
  obtain ⟨D,hD,hn⟩ := order_factor ha a
  have hd : D ≠ 0 := by rintro rfl; exact hn (by simp)
  have hx := pow_ne_zero (A.rootMultiplicity a) (X_sub_C_ne_zero a)
  have ht := congrArg (rootMultiplicity b) hD
  rw [rootMultiplicity_mul (mul_ne_zero hx hd),order_pow (X_sub_C_ne_zero _),
    rootMultiplicity_X_sub_C,ite_eq_right (Ne.symm he),mul_zero,zero_add] at ht
  have hh := congrArg natDegree hD
  rw [natDegree_mul hx hd,natDegree_pow,natDegree_X_sub_C,mul_one] at hh
  rw [ht]
  exact (Nat.add_le_add_left (order_le_degree D b) _).trans_eq hh.symm

theorem count [IsAlgClosed K] [CharP K 19] (h : Primitive A B E)
    (ha : A.natDegree = 9) (hb : B.natDegree = 12) (he : E.natDegree ≤ 16)
    (hz : A.coeff 0 = 0) (hw : Wide 9 12 A B) (hp : A^4 = B^3)
    (hh : ∀ z, A.rootMultiplicity z = 6 → B.rootMultiplicity z = 8 →
      11 ≤ E.rootMultiplicity z) : False := by
  have han := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hbn := ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)
  have hen := h.nonzero hbn
  have hr (z : K) : 4*A.rootMultiplicity z = 3*B.rootMultiplicity z := by
    have ht := congrArg (rootMultiplicity z) hp
    rwa [order_pow han,order_pow hbn] at ht
  have ht : 0 < A.rootMultiplicity 0 :=
    (rootMultiplicity_pos han).mpr (by rw [IsRoot.def,← coeff_zero_eq_eval_zero,hz])
  have low (z : K) : A.rootMultiplicity z < 9 := by
    by_contra! hn
    have := order_le_degree A z
    have hz' : z = 0 := by
      by_contra h'
      have := separate_bound han h'
      omega
    subst z
    have := hr 0
    rcases hw with ⟨i,hi,hx⟩|⟨j,hj,hx⟩
    · exact hx (zero_rows han (show A.rootMultiplicity 0 = 9 by omega) i hi)
    exact hx (zero_rows hbn (show B.rootMultiplicity 0 = 12 by omega) j hj)
  obtain ⟨a,hu⟩ : ∃ a, ∀ b, A.rootMultiplicity b = 6 → b = a := by
    by_cases hx : ∃ a, A.rootMultiplicity a = 6
    · obtain ⟨a,hx⟩ := hx
      refine ⟨a,fun b hy => ?_⟩
      by_contra h'
      have := separate_bound han h'
      omega
    exact ⟨0,fun b hy => (hx ⟨b,hy⟩).elim⟩
  have hv : A^2 ∣ (X-C a)*E := by
    refine dvd_of_orders (pow_ne_zero _ han) ?_
    intro z
    rw [order_pow han,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hen),
      rootMultiplicity_X_sub_C]
    have := hr z
    have := low z
    rcases show A.rootMultiplicity z = 0 ∨ A.rootMultiplicity z = 3 ∨ A.rootMultiplicity z = 6
      by omega with hx|hx|hx
    · simp [hx]
    · have := simple h han hbn hx (by omega)
      omega
    have := hh z hx (by omega)
    have hza := hu z hx
    subst z
    rw [ite_eq_left rfl]
    omega
  have := natDegree_le_of_dvd hv (mul_ne_zero (X_sub_C_ne_zero _) hen)
  rw [natDegree_pow,natDegree_mul (X_sub_C_ne_zero _) hen,natDegree_X_sub_C] at this
  omega

end J2.Integral364
