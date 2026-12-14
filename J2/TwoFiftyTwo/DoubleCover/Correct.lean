module

public import J2.TwoFiftyTwo.DoubleCover.Leading

/-! # Suppressing the third coefficient of the square minus cube by a shear -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E J : K} {f : Polynomial K}

theorem UnitPair.adjust (h : UnitPair P Q c d t D E J) (k : K) :
    UnitPair P (Q-C k*(x K^3*P)) c d t D E J := by
  have hb : border (Q-C k*(x K^3*P)) = border Q := by simp
  have hq : entry (Q-C k*(x K^3*P)) 0 9 = 1 := by
    rw [entry,← border_coeff,hb,border_coeff]
    exact h.q
  refine ⟨⟨h.left,⟨h.right.degree.sub ?_,?_,hq.trans_ne one_ne_zero⟩,h.low,
    h.high.sub ?_,h.corner,h.jn,h.en,?_⟩,h.p,hq⟩
  · exact (((bound_x _ _).pow 3).mul h.left.degree).C_mul k
  · simp only [map_sub,map_mul,map_pow,subst_C,subst_x]
    exact h.right.reg.sub ((((bound_x _ _).pow 3).mul h.left.reg).C_mul k)
  · exact ((((bound_x _ _).pow 3).mul h.low).C_mul k).mono (by decide)
  · have he := localJac_pad (show (6:ℤ) ≤ 9 by decide) 6 P P
    norm_num at he
    rw [localJac_sub,localJac_C_mul,he,
      show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero,mul_zero,sub_zero,h.source]

variable [CharZero K]

theorem UnitPair.error (h : UnitPair P Q c d t D E J) (hh : Head P Q f) :
    ∃ R : Plane K, Q^2-P^3 = x K^3*R ∧ ∃ k : K, border R = Polynomial.C k*f^5 := by
  have hj : x K^4 ∣ localJac 6 9 P Q := by
    rw [h.source]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hj' : x K^4 ∣ localJac 6 18 P (Q^2-P^3) := by
    rw [localJac_sub,show (18:ℤ) = ((2:ℕ):ℤ)*9 by decide,localJac_pow 6 9 P Q 2,
      show ((2:ℕ):ℤ)*9 = ((3:ℕ):ℤ)*6 by decide,localJac_pow 6 6 P P 3,
      show localJac 6 6 P P = 0 by unfold localJac; ring,mul_zero,sub_zero]
    exact dvd_mul_of_dvd_right hj _
  have hn := hh.monic.ne_zero
  have hd : 0 < (f^2).natDegree := by rw [Polynomial.natDegree_pow,hh.degree];decide
  have h₁ : x K^1 ∣ Q^2-P^3 := by
    rw [pow_one]
    apply x_dvd
    rw [map_sub,map_pow,map_pow,hh.left,hh.right]
    ring
  have h₂ := GD.bracket_step (D := 6) (z := 0) hj' (by decide) hh.left
    (pow_ne_zero _ hn) hd h₁ (by decide) (by intro i; rw [order_pow hn,hh.simple];omega)
  have h₃ := GD.bracket_step (D := 6) (z := 0) hj' (by decide) hh.left
    (pow_ne_zero _ hn) hd h₂ (by decide) (by intro i; rw [order_pow hn,hh.simple];omega)
  obtain ⟨R,hR⟩ := h₃
  refine ⟨R,hR,?_⟩
  rw [hR] at hj'
  have he := GD.bracket_order hj' (by decide)
  rw [hh.left] at he
  by_cases hr : border R = 0
  · exact ⟨0,by rw [hr,map_zero,zero_mul]⟩
  have hv : RowRel 6 (18-((3:ℕ):ℤ)) (f^2) (f^5) := by
    norm_num [RowRel,Polynomial.derivative_pow,map_ofNat]; ring
  obtain ⟨k,_,hk⟩ := he.unique hv (by decide) (pow_ne_zero _ hn) hr (pow_ne_zero _ hn)
  exact ⟨k,hk⟩

theorem UnitPair.correct (h : UnitPair P Q c d t D E J) (hh : Head P Q f) :
    ∃ V, UnitPair P V c d t D E J ∧ Head P V f ∧ x K^4 ∣ V^2-P^3 := by
  obtain ⟨R,hR,k,hk⟩ := h.error hh
  let a := k/2
  refine ⟨_,h.adjust a,⟨hh.monic,hh.degree,hh.simple,hh.left,by simp [hh.right]⟩,?_⟩
  have he : (Q-C a*(x K^3*P))^2-P^3 =
      x K^3*(R-C (2*a)*Q*P+C a^2*x K^3*P^2) := by
    rw [map_mul,map_ofNat]
    linear_combination hR
  rw [he,pow_succ (x K) 3]
  apply mul_dvd_mul_left
  apply x_dvd
  have ha : 2*a = k := by unfold a; ring
  simp [ha,hk,hh.left,hh.right]
  ring

end J2.TwoFiftyTwo.DoubleCover
