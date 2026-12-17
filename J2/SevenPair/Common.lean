module

public import J2.SevenPair.Site
public import J2.Twin.Rows

/-! # Third coefficient of the common defect and the first odd variation -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

theorem TwoEnds.defect (h : TwoEnds n P Q f J) : x K^22 ∣ localJac 9 45 P (Q^3-P^5) := by
  rw [localJac_sub,show localJac 9 45 P (Q^3) =
      ↑(3:ℕ)*Q^(3-1)*localJac 9 15 P Q from localJac_pow 9 15 P Q 3,
    show localJac 9 45 P (P^5) =
      ↑(5:ℕ)*P^(5-1)*localJac 9 9 P P from localJac_pow 9 9 P P 5,
    show localJac 9 9 P P = 0 by unfold localJac; ring,mul_zero,sub_zero,
    show localJac 9 15 P Q = MvPolynomial.C J*x K^22 from h.equation]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- The same constant controls the first odd variation at every centre. -/
theorem TwoEnds.common [CharZero K] (h : TwoEnds n P Q f J) :
    ∃ c : K, coeffX (Q^3-P^5) 3 = C c*f^14 := by
  have h₁ : x K^1 ∣ Q^3-P^5 := by
    rw [pow_one]
    apply x_dvd
    rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul,sub_eq_zero]
  have h₃ : x K^3 ∣ Q^3-P^5 := by
    apply dvd_raise h₁ (by decide)
    intro i hi hu hd hn
    have hr := localJac_relation hd h.defect (by omega)
    rw [h.first] at hr
    have ht := hr.orders (by decide) (pow_ne_zero _ h.monic.ne_zero) hn
      (by rw [natDegree_pow,h.degree]; have := h.pos; omega) 0
    rw [order_pow h.monic.ne_zero,h.leftRoot] at ht
    omega
  have ht := localJac_relation h₃ h.defect (by decide)
  rw [h.first] at ht
  by_cases hz : coeffX (Q^3-P^5) 3 = 0
  · exact ⟨0,by simp [hz]⟩
  have he : RowRel 9 (45-↑(3:ℕ)) (f^3) (f^14) := by
    rw [show (45:ℤ)-↑(3:ℕ) = ↑(14:ℕ)*3 by decide]
    apply RowRel.pow
    norm_num [RowRel,derivative_pow,map_ofNat]
    ring
  obtain ⟨c,_,hc⟩ := ht.unique he (by decide) (pow_ne_zero _ h.monic.ne_zero)
    hz (pow_ne_zero _ h.monic.ne_zero)
  exact ⟨c,hc⟩

theorem factor_lead (hp : Bound (inward 2 5) P (-(n:ℤ)))
    (hu : 5*i+2*j ≤ n+1) :
    ∃ G : Polynomial K, coeffX P i = X^j*G ∧ G.eval 0 = entry P i j := by
  have hd : X^j ∣ coeffX P i := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    rw [coeffX_coeff]
    exact below hp (by omega)
  obtain ⟨G,hG⟩ := hd
  refine ⟨G,hG,?_⟩
  rw [← coeffX_coeff,hG,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]

theorem third_cube (Q : Plane K) :
    coeffX (Q^3) 3 = 3*border Q^2*coeffX Q 3+6*border Q*coeffX Q 1*coeffX Q 2+coeffX Q 1^3 := by
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [coeffX_mul,Finset.sum_range_succ]
  ring

theorem third_fifth (P : Plane K) :
    coeffX (P^5) 3 = 5*border P^4*coeffX P 3+20*border P^3*coeffX P 1*coeffX P 2+
      10*border P^2*coeffX P 1^3 := by
  rw [show P^5 = P*P*P*P*P by ring]
  norm_num [coeffX_mul,Finset.sum_range_succ]
  ring

theorem read_common {c : K} (h : Tie P Q 3 5 7 2 5)
    (hp : border P = (X^7*M)^3) (hq : border Q = (X^7*M)^5)
    (hc : coeffX (Q^3-P^5) 3 = C c*(X^7*M)^14) (hm : M.eval 0 = a) :
    3*a^10*entry Q 3 28+6*a^5*entry Q 1 33*entry Q 2 30-
    5*a^12*entry P 3 14-20*a^9*entry P 1 19*entry P 2 16 = c*a^14 := by
  obtain ⟨U,hU,u⟩ := factor_lead (n := 42) h.first (i := 1) (j := 19) (by decide)
  obtain ⟨V,hV,v⟩ := factor_lead (n := 42) h.first (i := 2) (j := 16) (by decide)
  obtain ⟨W,hW,w⟩ := factor_lead (n := 42) h.first (i := 3) (j := 14) (by decide)
  obtain ⟨A,hA,t⟩ := factor_lead (n := 70) h.second (i := 1) (j := 33) (by decide)
  obtain ⟨B,hB,r⟩ := factor_lead (n := 70) h.second (i := 2) (j := 30) (by decide)
  obtain ⟨D,hD,s⟩ := factor_lead (n := 70) h.second (i := 3) (j := 28) (by decide)
  rw [coeffX_sub,third_cube,third_fifth,hp,hq,hU,hV,hW,hA,hB,hD] at hc
  have he : 3*M^10*D+6*M^5*A*B+X*A^3-5*M^12*W-20*M^9*U*V-10*X*M^6*U^3 = C c*M^14 := by
    apply mul_left_cancel₀ (pow_ne_zero 98 (X_ne_zero (R := K)))
    linear_combination hc
  have hi := congrArg (eval (0:K)) he
  simpa [hm,u,v,w,t,r,s] using hi

end J2.SevenPair
