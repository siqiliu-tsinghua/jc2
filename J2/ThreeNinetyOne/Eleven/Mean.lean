module

public import J2.ThreeNinetyOne.Eleven.Interpolate

/-! # The sum of the constant terms of the two centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue

variable {K : Type*} [Field K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

def test (a b c d e s : K) := arc (-a) (-b) (-c)*arc (-d) (-e) (-s)

theorem monic_arc (a b c : K) : MonicY (arc a b c) 1 := by
  have hy : MonicY (y K) 1 :=
    ⟨by simpa using bound_y_pow K 1,by simpa using slice_y_pow (K := K) 1 1⟩
  have hx := bound_x K (axis 1)
  exact ((hy.add ((hx.pow 2).C_mul a) (by decide)).add (hx.C_mul b) (by decide)).add
    (bound_C _ c) (by decide)

theorem test_monic (a b c d e s : K) : MonicY (test a b c d e s) 2 :=
  (monic_arc _ _ _).mul (monic_arc _ _ _)

theorem test_bound (a b c d e s : K) : Bound (dir 1 2) (test a b c d e s) 4 :=
  (arc_bound _ _ _).mul (arc_bound _ _ _)

theorem test_swap (a b c d e s : K) : test a b c d e s = test d e s a b c :=
  mul_comm _ _

theorem test_side (a b c d e s : K) :
    Bound (dir 1 (-1)) (subst (x K) (arc a b c) (test a b c d e s)) 1 := by
  have he : subst (x K) (arc a b c) (test a b c d e s) =
      y K * arc (a-d) (b-e) (c-s) := by
    simp only [test,arc,map_mul,map_add,map_pow,map_neg,map_sub,subst_y,subst_x,subst_C]
    ring
  have hx := bound_x K (dir 1 (-1))
  have hy := bound_y K (dir 1 (-1))
  rw [he]
  have hz : Bound (dir 1 (-1)) (arc (a-d) (b-e) (c-s)) 2 :=
    (((hy.mono (by decide : dir 1 (-1) 1 ≤ 2)).add ((hx.pow 2).C_mul _)).add
      ((hx.C_mul _).mono (by decide))).add ((bound_C _ _).mono (by decide))
  exact hy.mul hz

theorem test_border (a b c d e s : K) :
    border (test a b c d e s) = (Polynomial.X-Polynomial.C c)*(Polynomial.X-Polynomial.C s) := by
  simp [test,arc,sub_eq_add_neg]

theorem mean_entry (hm : MonicY P 48) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s) :
    (border P).coeff 47 = (border (test a b c d e s)^24).coeff 47 := by
  have hi := hm.sub ((test_monic a b c d e s).pow 24)
  have he : Bound (dir 1 2) (P-test a b c d e s^24) 93 := by
    apply interpolate hi ha (b := b) (c := c) (e := e) (s := s)
    · rw [map_sub,map_pow]
      exact h₁.1.sub ((test_side a b c d e s).pow 24)
    rw [test_swap,map_sub,map_pow]
    exact h₂.1.sub ((test_side d e s a b c).pow 24)
  have hz : entry (P-test a b c d e s^24) 0 47 = 0 := by
    by_contra hh
    have := he _ (mem_support_iff.mpr hh)
    norm_num [wt_idx] at this
  rw [entry,← border_coeff,map_sub,map_pow,Polynomial.coeff_sub,sub_eq_zero] at hz
  exact hz

open Polynomial in
theorem Input.mean [CharZero K] (h : Input P Q R β J) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s) :
    6*(c+s) = -β := by
  have hm := h.data.table.monic
  have ht : (border P).nextCoeff = (border (test a b c d e s)^24).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by rw [hm.border_degree]; decide),hm.border_degree,
      nextCoeff_of_natDegree_pos (by rw [natDegree_pow,(test_monic _ _ _ _ _ _).border_degree]; decide),natDegree_pow,(test_monic _ _ _ _ _ _).border_degree]
    exact mean_entry hm ha h₁ h₂
  have hb : Polynomial.X+Polynomial.C β = Polynomial.X-Polynomial.C (-β) := by simp
  rw [h.data.first,hb,test_border,
    ((monic_X_pow 11).mul (monic_X_sub_C (-β))).nextCoeff_pow,
    (monic_X_pow 11).nextCoeff_mul (monic_X_sub_C (-β)),
    ((monic_X_sub_C c).mul (monic_X_sub_C s)).nextCoeff_pow,
    (monic_X_sub_C c).nextCoeff_mul (monic_X_sub_C s),nextCoeff_X_sub_C,
    nextCoeff_X_sub_C,nextCoeff_X_sub_C] at ht
  have hx : (Polynomial.X^11 : K[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simp)]
    simp [Polynomial.coeff_X_pow]
  rw [hx] at ht
  simp only [nsmul_eq_mul] at ht
  push_cast at ht
  linear_combination ht/4

end J2.ThreeNinetyOne.Eleven
