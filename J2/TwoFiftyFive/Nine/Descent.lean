module

public import J2.TwoFiftyFive.Nine.Pull
public import J2.Moment.Unit

/-! # Descending polynomial quotient jets through the quadratic orbit -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

variable {H W Z : Plane K}

theorem lift_cancel (hm : MonicY P m) (hr : Low R m)
    (hd : x K^n ∣ y K*lift D R-lift D P*Z) : x K^n ∣ R := by
  induction n generalizing R Z with
  | zero => simp
  | succ n ih =>
    obtain ⟨T,ht⟩ := hd
    rw [pow_succ',mul_assoc] at ht
    have he := congrArg border ht
    simp only [map_sub,map_mul,border_lift,border_x,border_y,zero_mul,sub_eq_zero] at he
    have hh : border R = 0 := by
      by_contra hn
      have hv := Polynomial.natDegree_le_of_dvd
        (show (border (lift D P)) ∣ Polynomial.X*(border R).comp (Polynomial.X^2) by
          rw [border_lift,he]; exact dvd_mul_right _ _) (by
            apply mul_ne_zero Polynomial.X_ne_zero
            exact (Polynomial.expand_ne_zero (by decide : 0 < 2)).mpr hn)
      have hl := (Polynomial.natDegree_lt_iff_degree_lt hn).mpr (low_border hr)
      rw [border_lift,Polynomial.natDegree_comp,hm.border_degree,Polynomial.natDegree_X_pow] at hv
      have hd := Polynomial.natDegree_mul_le
        (p := Polynomial.X) (q := (border R).comp (Polynomial.X^2))
      rw [Polynomial.natDegree_X,Polynomial.natDegree_comp,Polynomial.natDegree_X_pow] at hd
      omega
    have hp : (border P).comp (Polynomial.X^2) ≠ 0 :=
      (Polynomial.expand_ne_zero (by decide : 0 < 2)).mpr hm.border_ne
    rw [hh,Polynomial.zero_comp,mul_zero,eq_comm] at he
    obtain ⟨A,rfl⟩ := x_dvd hh
    obtain ⟨B,rfl⟩ := x_dvd ((mul_eq_zero.mp he).resolve_left hp)
    have h₁ : x K^n ∣ y K*lift D A-lift D P*B := by
      rw [map_mul,show lift D (x K) = x K from subst_x _ _] at ht
      exact ⟨T,mul_left_cancel₀ (X_ne_zero 0 : x K ≠ 0) (by linear_combination ht)⟩
    have h₂ := ih (low_of_pad (n := 1) (by simpa using hr)) h₁
    rw [pow_succ']
    exact mul_dvd_mul_left _ h₂

theorem descend_clear {k d : ℕ} (hm : 0 < m) (hp : Bound (axis 1) P m)
    (ht : (slice P m).eval 0 = 1) (hq : Bound (axis 1) Q (↑(m+d:ℕ)))
    (he : x K^k ∣ y K*lift D Q-lift D P*Z) :
    ∃ W, Moment.Box W (k-1) d ∧ x K^k ∣ Q-P*W := by
  obtain ⟨B,u,h⟩ := Moment.model hp ht k
  have hs : Moment.Quiet B (along u*Q) m k := by
    intro L T hr i hi
    apply x_dvd_entry _ hi
    apply lift_cancel h.monic hr (D := D)
      (Z := lift D (L*along u)*lift D (along (slice P m))*Z-y K*lift D T)
    obtain ⟨A,hA⟩ := he
    obtain ⟨V,hV⟩ := h.repr
    have hv := congrArg (lift D) hV
    rw [map_sub,map_mul,map_mul,map_pow,show lift D (x K) = x K from subst_x _ _] at hv
    refine ⟨lift D (L*along u)*(A+lift D V*Z),?_⟩
    simp only [map_sub,map_mul]
    linear_combination lift D L*lift D (along u)*hA + lift D L*lift D (along u)*Z*hv
  obtain ⟨W,ha,hb,hw⟩ := h.clear hm le_rfl hq hs
  exact ⟨W,⟨hb.mono (by omega),ha.mono (by omega)⟩,hw⟩

end J2.TwoFiftyFive.Nine
