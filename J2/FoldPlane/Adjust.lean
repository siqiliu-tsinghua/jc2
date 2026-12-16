module

public import J2.FoldPlane.Motion

/-! # Normalizing the free sixth and eighth coefficients after translation -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}

def launch (n : ℕ) (z : K) (P : Plane K) := C z*diag K n*P

theorem launch_dvd (n : ℕ) (z : K) (P : Plane K) : x K^n ∣ launch n z P :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (diag_dvd K n) _) _

theorem tab_launch (n : ℕ) (z : K) (P : Plane K) (k m : ℕ) :
    tab (launch n z P) k m =
      if n ≤ k ∧ n ≤ m then z*tab P (k-n) (m-n) else 0 :=
  tab_atom P n n k m z

theorem cross_launch (P Q : Plane K) (r n s : ℕ) (z : K) :
    cross r (n+s) P (launch n z Q) = launch n z (cross r s P Q) := by
  rw [launch,mul_assoc,cross_scale,cross_diag,launch,mul_assoc]

theorem resolve (n : ℕ) (P : Plane K) (h : tab Q 0 0 ≠ 0) :
    ∃ z, tab (P+launch n z Q) n n = 0 := by
  refine ⟨-(tab P n n)/tab Q 0 0,?_⟩
  rw [tab,entry_add,← tab,← tab,tab_launch,ite_eq_left (by simp),Nat.sub_self,
    div_mul_cancel₀ _ h,add_neg_cancel]

structure Ten (P Q W : Plane K) (J : K) : Prop where
  first : Agree 10 (cross 8 12 P Q) (C J*(x K^6*y K^17))
  left : Agree 7 (cross 8 18 P W) (2*y K^11*Q)
  right : Agree 7 (cross 12 18 Q W) (3*y K^11*P^2)

theorem Ten.shiftQ (h : Ten P Q W J) (hp : Agree 3 P (A^2)) (u : K) :
    Ten P (Q+launch 8 u A) W J := by
  have hh : x K^3 ∣ cross 8 4 P A := by
    have he := hp.cross 8 4 (Agree.refl A)
    rw [cross_swap 8 4 (A^2),show cross 4 8 A (A^2) = _ from cross_sq 4 4 A A,
      cross_self,mul_zero,neg_zero,Agree,sub_zero] at he
    exact he
  have ht : Agree 7 (Q+launch 8 u A) Q := by
    rw [Agree,add_sub_cancel_left]
    exact (pow_dvd_pow _ (by decide : 7 ≤ 8)).trans (launch_dvd _ _ _)
  refine ⟨Agree.trans ?_ h.first,h.left.trans ((Agree.refl _).mul ht.symm),
    (ht.cross 12 18 (.refl _)).trans h.right⟩
  rw [cross_add,Agree,add_sub_cancel_left,
    show cross 8 12 P (launch 8 u A) = _ from cross_launch P A 8 8 4 u,launch]
  apply (pow_dvd_pow _ (by decide : 10 ≤ 8+3)).trans
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (diag_dvd _ _) _) hh

theorem Ten.shiftW (h : Ten P Q W J) (t : K) : Ten P Q (W+launch 6 t Q) J := by
  have hh : x K^1 ∣ cross 8 12 P Q := by
    have hv : x K^6 ∣ C J*(x K^6*y K^17) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left ((pow_dvd_pow _ (by decide : 1 ≤ 6)).trans hv)).mp (h.first.weaken (by decide))
  refine ⟨h.first,Agree.trans ?_ h.left,?_⟩
  · rw [cross_add,Agree,add_sub_cancel_left,
      show cross 8 18 P (launch 6 t Q) = _ from cross_launch P Q 8 6 12 t,launch]
    rw [show 7 = 6+1 by rfl,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (diag_dvd _ _) _) hh
  rw [cross_add,show cross 12 18 Q (launch 6 t Q) = _ from cross_launch Q Q 12 6 12 t,
    cross_self,launch,mul_zero,add_zero]
  exact h.right

end J2.FoldPlane
