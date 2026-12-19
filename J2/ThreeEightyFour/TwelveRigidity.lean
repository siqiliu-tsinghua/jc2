module

public import J2.ThreeEightyFour.TwelveFlow

/-! # Rigidity of the opposite parity at a six by nine terminal face -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B D E W : K[X]}

def Linear (i : ℕ) (A B D E : K[X]) : Prop :=
  (2-i:K[X])*D*derivative B-3*derivative D*B+
    2*A*derivative E-(3-i:K[X])*derivative A*E = 0

omit [IsAlgClosed K] in
private theorem parity_degree (h : Linear i A B D E) (hd : A.natDegree = 6)
    (he : 2*A*derivative B-3*derivative A*B = C J) (ht : D.natDegree ≤ 4)
    (hw : W = 2*A*E-3*B*D) (hn : W ≠ 0) : W.natDegree + 3*i = 15 := by
  have hu : (5-i:K[X])*((X*derivative A)*W)-2*(A*(X*derivative W)) =
      (5-i:K[X])*C J*(X*D) := by
    rw [hw]
    unfold Linear at h
    simp only [derivative_sub,derivative_mul,derivative_ofNat]
    linear_combination -2*X*A*h + (5-i:K[X])*X*D*he
  have hh : (C J*(X*D)).natDegree < A.natDegree+W.natDegree := by
    refine (natDegree_C_mul_le ..).trans_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_X,hd]; omega
  rw [mul_assoc (5-(i:K[X])) (C J)] at hu
  have hv := congrArg (fun F : K[X] => F.coeff (A.natDegree+W.natDegree)) hu
  simp only [sub_mul,coeff_sub,coeff_natCast_mul,
    coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt hh] at hv
  rw [coeff_mul_add_eq_of_natDegree_le (euler A).1 le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler W).1,
    (euler A).2,(euler W).2] at hv
  have ha : A ≠ 0 := by rintro rfl; simp at hd
  have hq : (W.natDegree:K)+3*i = 15 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
      (show A.coeff A.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr ha)
      (show W.coeff W.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hn)) (show (2:K) ≠ 0 by norm_num))
    rw [hd] at hv ⊢
    push_cast at hv
    linear_combination -hv
  exact_mod_cast hq

omit [IsAlgClosed K] in
theorem rigid (h : Linear i A B D E) (hd : A.natDegree = 6) (hj : J ≠ 0)
    (he : 2*A*derivative B-3*derivative A*B = C J) (ht : D.natDegree ≤ 4)
    (hp : A.comp (-X) = A) (hq : B.comp (-X) = -B)
    (hu : D.comp (-X) = -C ((-1:K)^i)*D) (hv : E.comp (-X) = C ((-1:K)^i)*E) :
    D = 0 ∧ E = 0 := by
  let W := 2*A*E-3*B*D
  have hw : W = 0 := by
    by_contra hn
    have hw := parity_degree h hd he ht rfl hn
    have hc : W.comp (-X) = C ((-1:K)^i)*W := by
      unfold W
      rw [sub_comp,mul_comp,mul_comp,hp,hv,mul_comp,mul_comp,hq,hu]
      norm_num
      ring
    have eq := congrArg (fun F : K[X] => F.coeff W.natDegree) hc
    rw [show (-X:K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,coeff_C_mul] at eq
    change W.natDegree + 3*i = 15 at hw
    have ho : Odd (i+W.natDegree) := ⟨7-i,by omega⟩
    have hh : ((-1:K)^W.natDegree)^2 = -1 := by
      have hv' : W.coeff W.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
      have ha' : (-1:K)^W.natDegree = (-1:K)^i := mul_right_cancel₀ hv' (by
        linear_combination eq)
      calc
        _ = (-1:K)^i * (-1)^W.natDegree := by rw [pow_two,ha']
        _ = -1 := by rw [← pow_add,ho.neg_one_pow]
    have h₀ : ((-1:K)^W.natDegree)^2 = 1 := by
      rw [← pow_mul,mul_comm,pow_mul];norm_num
    exact absurd (h₀.symm.trans hh) (by norm_num)
  unfold W at hw
  have ha : A ≠ 0 := by rintro rfl; simp at hd
  have hu' : D = 0 := by
    by_contra hn
    have hv' : A ∣ C J * D := by
      refine ⟨2*derivative B*D-2*derivative A*E,?_⟩
      linear_combination -D*he + derivative A*hw
    have hl := natDegree_le_of_dvd hv' (mul_ne_zero (C_ne_zero.mpr hj) hn)
    rw [natDegree_C_mul hj] at hl
    omega
  rw [hu',mul_zero,sub_zero] at hw
  exact ⟨hu',(mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) ha)⟩

end J2.ThreeEightyFour.Twelve
