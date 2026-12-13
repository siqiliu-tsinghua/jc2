module

public import J2.Quartic.Normalize

/-! # Polynomial part of the square root and division of the squared remainder -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B : Polynomial K} {J : K}

def quartic (a b c : K) := X^4+(C a*X^2+C b*X+C c)
def cubic (d e f g : K) := C d*X^3+C e*X^2+C f*X+C g
def quad (r s t : K) := C r*X^2+C s*X+C t

theorem quartic_form (a b c : K) :
    (quartic a b c).Monic ∧ (quartic a b c).natDegree = 4 := by
  have ht : (C a*X^2+C b*X+C c).natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (by
      simpa using ((natDegree_C_mul_X_pow_le b 1).trans (show 1 ≤ 2 by decide)))
  unfold quartic
  exact ⟨monic_X_pow_add (degree_lt_degree (p := C a*X^2+C b*X+C c) (q := X^4)
    (by rw [natDegree_X_pow]; omega) |>.trans_le (by simp)),
    (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega)).trans
      (natDegree_X_pow _)⟩

theorem cubic_degree (a b c d : K) : (cubic a b c d).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [cubic,coeff_add,coeff_X,coeff_C,
    show n ≠ 0 by omega,show 1 ≠ n by omega,show n ≠ 2 by omega,show n ≠ 3 by omega]

theorem quad_degree (a b c : K) : (quad a b c).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [quad,coeff_add,coeff_X,coeff_C,
    show n ≠ 0 by omega,show 1 ≠ n by omega,show n ≠ 2 by omega]

theorem division (a b c d e f g t : K) (ht : t = e^2+2*d*f-a*d^2) :
    cubic d e f g ^ 2-quartic a b c*quad (d^2) (2*d*e) t =
      cubic (2*d*g+2*e*f-2*a*d*e-b*d^2) (f^2+2*e*g-a*t-2*b*d*e-c*d^2)
        (2*f*g-b*t-2*c*d*e) (g^2-c*t) := by
  norm_num [cubic,quartic,quad,ht,map_ofNat]
  ring

variable [CharZero K]

theorem half (x : K) : ∃ a : K, x = 2*a := ⟨x/2,by ring⟩

theorem Terminal.parts (h : Terminal A B J) :
    ∃ a b c d e f g : K, A = quartic a b c ^ 2 + 2*cubic d e f g := by
  obtain ⟨a,ha⟩ := half (A.coeff 6)
  obtain ⟨b,hb⟩ := half (A.coeff 5)
  obtain ⟨c,hc⟩ := half (A.coeff 4-a^2)
  obtain ⟨d,hd⟩ := half (A.coeff 3-2*a*b)
  obtain ⟨e,he⟩ := half (A.coeff 2-b^2-2*a*c)
  obtain ⟨f,hf⟩ := half (A.coeff 1-2*b*c)
  obtain ⟨g,hg⟩ := half (A.coeff 0-c^2)
  refine ⟨a,b,c,d,e,f,g,?_⟩
  have h₈ : A.coeff 8 = 1 := by rw [← h.a,h.am.coeff_natDegree]
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow,h.a]
  norm_num [Finset.sum_range_succ,quartic,cubic,ha,hb,sub_eq_iff_eq_add.mp hc,
    sub_eq_iff_eq_add.mp hd,sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he),
    sub_eq_iff_eq_add.mp hf,sub_eq_iff_eq_add.mp hg,h.depressed,h₈,map_ofNat]
  ring

end J2.Quartic
