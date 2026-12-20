module

public import J2.ThreeEightyNine.TwoGains

/-! # Both exterior branches have nonzero marked points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

theorem Three.four_zeros (g : Three P Q R T f J 2 4) (h : Mother f F L W c)
    (m : Forms A b F)
    (h₀ : row T 4 (F^2) = 0) (h₁ : row T 4 (F^2*(X-C b)) = 0)
    (h₂ : row T 4 (m.quad 0*F^2) = 0) (h₃ : row T 4 ((X-C b)*(m.quad 0*F^2)) = 0) :
    False := by
  let ν := (row T 4).comp (LinearMap.mul K K[X] (F^2))
  let Z := X-C b
  have ha : ν 1 = 0 := by change row T 4 (F^2*1) = 0; rwa [mul_one]
  have hb : ν Z = 0 := h₁
  have hd : ν (m.quad 0) = 0 := by
    change row T 4 (F^2*m.quad 0) = 0
    rwa [mul_comm]
  have he : ν (Z*m.quad 0) = 0 := by
    change row T 4 (F^2*((X-C b)*m.quad 0)) = 0
    rwa [mul_comm,mul_assoc]
  have hx : ν (Z^2) = 0 := by
    rw [show m.quad 0 = Z^2+C m.B*Z+C m.U*1 by simp [Z,Forms.quad],
      map_add,map_add,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
      ha,hb,smul_zero,smul_zero,add_zero,add_zero] at hd
    exact hd
  have hy : ν (Z^3) = 0 := by
    rw [show Z*m.quad 0 = Z^3+C m.B*Z^2+C m.U*Z by unfold Z Forms.quad; rw [sub_zero]; ring,
      map_add,map_add,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
      hx,hb,smul_zero,smul_zero,add_zero,add_zero] at he
    exact he
  have hv : ∀ i < 4, ν ((X-C b)^i) = 0 := by
    intro i hi
    interval_cases i
    · simpa using ha
    · simpa only [pow_one] using hb
    · exact hx
    · exact hy
  apply g.no_affine h (E:=Moment.numerator ν (F^2))
  · exact Moment.numerator_degree ν _ (s:=4) (by rw [natDegree_pow,h.three]) (Five.unshift hv)
  intro z hz
  have hf : F.eval z = 0 := h.root hz
  have hv' : numer T F 1 = F^2 * Moment.numerator (row T 4) (F^2) +
      Moment.numerator ν (F^2) := by
    rw [numer,show 1+3*1 = 2+2 by decide,pow_add,Moment.numerator_mul]
  simp [hv',derivative_mul,derivative_pow,hf]

namespace Twin

theorem active (g : Twin P Q R T f J A 4) (h : Charts P Q A b a)
    (hf : Mother f F L W c) (m : Forms A b F)
    (ht : t*entry (T 2) 3 65 = row T 4 (F^2*(X-C b))) : t ≠ 0 ∧ Active A a := by
  have ht' : t ≠ 0 := by
    rintro rfl
    have he (z : K) (hz : z^2 = A) : (a z).w = 0 := by
      have hn : z ≠ 0 := fun hh => g.ne (by rw [← hz,hh]; simp)
      have hh := g.balance h hf m ht hz
      rw [zero_mul] at hh
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_pow_eq_zero hh)).resolve_left hn)).resolve_left
        (mul_ne_zero (by norm_num) hn)
    have hq : Gains A b a m.q 3 4 3 :=
      ⟨m.mid_q,fun z hz => (m.third_q _ hz (g.calibrate h hf m hz)).zero
        (by rw [he z hz,mul_zero,mul_zero]),(g.gains h hf m).1.side⟩
    have hH : Gains A b a (m.H₂ 0) 0 4 3 :=
      ⟨Van.nil _,fun z hz => (m.third_H _ hz 0 (g.calibrate h hf m hz)).zero
        (by rw [he z hz,mul_zero]),((g.gains h hf m).2 0).side⟩
    have hv := hH.mul (hq.pow 2)
    have hj := (m.test_H 0).mul m.test_q.sq
    have hd : F ∣ 2*F*(-C A*(X-C b)) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : F ∣ m.quad 0*(2*F*(-C A*(X-C b))) + -C A*F^2 :=
      dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    rw [zero_mul] at ht
    refine g.toThree.four_zeros hf m
      ((hq.pow 2).read g h hf m.test_q.sq hd (by decide) (.inr (by decide))) ht.symm
      (hv.read g h hf hj hd' (by decide) (.inr (by decide))) ?_
    apply ((Gains.line A b a).mul hv).read g h hf ((Jet.line b).mul hj) _ (by decide)
      (.inr (by decide))
    rw [zero_mul,add_zero]
    exact dvd_mul_of_dvd_right hd' _
  refine ⟨ht',fun z hz he => ?_⟩
  have hn : z ≠ 0 := fun hh => g.ne (by rw [← hz,hh]; simp)
  have hh := g.balance h hf m ht hz
  rw [he,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  exact mul_ne_zero ht' hn hh.symm

end Twin

end J2.ThreeEightyNine.Eights
