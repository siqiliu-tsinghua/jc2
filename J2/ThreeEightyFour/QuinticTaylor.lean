module

public import J2.ThreeEightyFour.QuinticHead

/-! # Second order truncation of the sixth power of the leading root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K]
variable {R Z : K[X]}

structure Window (f G Z : K[X]) : Prop where
  left : f.natDegree = 12
  right : G.natDegree = 15
  bound : Z.natDegree < 13
  unit : Z.coeff 0 = 1
  four : Z.coeff 4 = 0
  five : Z.coeff 5 = 0
  seven : (Z^2).coeff 7 = 0
  ten : (Z^3).coeff 10 = 0
  thirteen : (C (5:K)*Z^4-C (4:K)*Z^5).coeff 13 = 0
  head : Agree 13 (Z^5) f
  tail : Agree 26 (C (6:K)*(Z*f)-Z^6) (C (5:K)*G)

omit [CharZero K] in
theorem stationary (h : Agree 13 Z R) (hz : Z.eval 0 = 1) (hr : R.eval 0 = 1) :
    (C (5:K)*Z^4-C (4:K)*Z^5).coeff 13 =
      (C (5:K)*R^4-C (4:K)*R^5).coeff 13 := by
  obtain ⟨T,ht⟩ := h
  have h4 : Z^4-R^4 = X^13*(T*(Z^3+Z^2*R+Z*R^2+R^3)) := by
    rw [← mul_assoc,← ht]
    ring
  have h5 : Z^5-R^5 = X^13*(T*(Z^4+Z^3*R+Z^2*R^2+Z*R^3+R^4)) := by
    rw [← mul_assoc,← ht]
    ring
  have co (p : K[X]) : (X^13*p).coeff 13 = p.eval 0 := by
    simpa [coeff_zero_eq_eval_zero] using coeff_X_pow_mul p 13 0
  have hf := congrArg (fun p : K[X] => p.coeff 13) h4
  have hg := congrArg (fun p : K[X] => p.coeff 13) h5
  simp only [coeff_sub,co,eval_mul,eval_add,eval_pow,hz,hr] at hf hg
  simp only [coeff_sub,coeff_C_mul]
  linear_combination 5*hf - 4*hg

omit [CharZero K] in
theorem taylor (h : Agree 13 Z R) :
    Agree 26 (C (6:K)*(Z*R^5)-Z^6) (C (5:K)*R^6) := by
  have hd : X^26 ∣ (Z-R)^2 := by
    rw [show 26 = 13*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd h _
  apply dvd_trans hd
  refine ⟨-(Z^4+2*Z^3*R+3*Z^2*R^2+4*Z*R^3+5*R^4),?_⟩
  simp only [map_ofNat]
  ring

theorem Seed.window (h : Seed f G R) : ∃ Z, Window f G Z ∧ Agree 13 Z R := by
  let Z := R %ₘ (X^13)
  have hz : Agree 13 Z R := by
    apply Agree.symm
    refine ⟨R /ₘ (X^13),?_⟩
    rw [show Z = _ from modByMonic_eq_sub_mul_div R (X^13),sub_sub_cancel]
  have hd : Z.natDegree < 13 := by
    simpa using natDegree_modByMonic_lt R (monic_X_pow 13)
      (fun he => by simpa using congrArg natDegree he)
  have hf := h.root.congr
  rw [pow_one] at hf
  have hg : Agree 27 (R^6) G := Agree.of_coeff ((root_power h.root 6).unique h.pair)
  have h0 : Z.coeff 0 = 1 := (hz.coeff (by decide)).trans
    ((coeff_zero_eq_eval_zero _).trans h.root.value)
  refine ⟨Z, ⟨h.left,h.right,hd,h0,(hz.coeff (by decide)).trans h.four,
    (hz.coeff (by decide)).trans h.five,((hz.pow 2).coeff (by decide)).trans h.seven,
    ((hz.pow 3).coeff (by decide)).trans h.ten,?_,(hz.pow 5).trans (hf.lower (by decide)),?_⟩,hz⟩
  · rw [stationary hz (by rwa [← coeff_zero_eq_eval_zero]) h.root.value,coeff_sub,
      coeff_C_mul,coeff_C_mul,h.thirteen,hf.coeff (by decide),
      coeff_eq_zero_of_natDegree_lt (by rw [h.left]; decide)]
    ring
  · exact (((Agree.refl _).mul ((Agree.refl Z).mul (hf.symm.lower (by decide)))).sub
      (Agree.refl _)).trans ((taylor hz).trans ((Agree.refl _).mul (hg.lower (by decide))))

end J2.ThreeEightyFour.Quintic
