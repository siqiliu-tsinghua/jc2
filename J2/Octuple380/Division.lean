module

public import J2.Octuple380.Reverse
public import J2.Good.IntegralJet

/-! # The logarithmic derivative through order forty -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open GD
local notation "δ" => GD.radial

theorem unit_zero (hf : f.coeff 0 = 1) : f.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero,hf]
  exact one_ne_zero

theorem read0 (P Q : K[X]) : (P*Q).coeff 0 = P.coeff 0*Q.coeff 0 :=
  by simp

theorem read1 (P Q : K[X]) :
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
  simp [Finset.sum_range_succ]

theorem divided (hf : f.coeff 0 = 1) (P : K[X]) (n : ℕ) :
    ∃ H R, f*H = P+X^n*R := by
  obtain ⟨H,R,hr⟩ := Good.quotient_jet hf n P
  exact ⟨H,R,by rw [mul_comm,hr.symm]; ring⟩

variable [CharZero K]

theorem Reverse.jet (h : Reverse f g U B W S V a b J) : Jet 7 3 19 f U := by
  apply (jet_iff (by decide : 0 < 3) (by rw [← coeff_zero_eq_eval_zero,h.f0])
    (by rw [← coeff_zero_eq_eval_zero,h.u0])).mpr
  rw [h.first]
  exact ⟨6*C b*f-7*X*B,by ring⟩

theorem Reverse.read_first (h : Reverse f g U B W S V a b J)
    (hh : f*H = δ f*U+X^41*R) :
    9*b = H.coeff 19 ∧ B.coeff 0 = -H.coeff 20 ∧
      B.coeff 1 = -H.coeff 21-f.coeff 1*H.coeff 20 := by
  let P := 7*H-3*δ U-6*C b*X^19
  have hp : f*P = X^20*(-7*B+7*X^21*R) := by
    have he := h.first
    rw [theta] at he
    unfold P
    linear_combination he + 7*hh
  obtain ⟨Q,hq⟩ := (xpow_cancel (q := 20) (g := P) (unit_zero h.f0)).mp
    (show X^20 ∣ f*P from ⟨_,hp⟩)
  have hr : f*Q = -7*B+7*X^21*R := by
    rw [hq,mul_left_comm] at hp
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hp
  have ht := congrArg (fun p : K[X] => p.coeff 19) hq
  have h₀ := congrArg (fun p : K[X] => p.coeff 20) hq
  have h₁ := congrArg (fun p : K[X] => p.coeff 21) hq
  have ha := congrArg (fun p : K[X] => p.coeff 0) hr
  have hb := congrArg (fun p : K[X] => p.coeff 1) hr
  have hd := h.du
  have h20 : (X^20*Q).coeff 20 = Q.coeff 0 := by simpa using coeff_X_pow_mul Q 20 0
  have h21 : (X^20*Q).coeff 21 = Q.coeff 1 := by simpa using coeff_X_pow_mul Q 20 1
  have hl (i : ℕ) (hi : i < 21) : (X^21*R).coeff i = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right ..) i hi
  norm_num [P,mul_assoc,coeff_ofNat_mul,radial_coeff,h.u19,coeff_X_pow,
    X_pow_dvd_iff.mp (dvd_mul_right (X^20) Q) 19 (by decide),h20,h21,
    coeff_eq_zero_of_natDegree_lt (show U.natDegree < 20 by omega),
    coeff_eq_zero_of_natDegree_lt (show U.natDegree < 21 by omega)] at ht h₀ h₁
  norm_num [mul_assoc,coeff_ofNat_mul,read0,read1,h.f0,hl 0 (by decide),hl 1 (by decide),
    neg_mul] at ha hb
  refine ⟨?_,?_,?_⟩
  · linear_combination -ht/7
  · linear_combination (ha+h₀)/7
  linear_combination (hb+h₁+f.coeff 1*h₀)/7

omit [CharZero K] in
theorem Reverse.series (h : Reverse f g U B W S V a b J)
    (hh : f*H = δ f*U+X^41*R) :
    ∃ P, Agree 4 S (f*P) ∧ V-(9*U^2-U*H) = X^37*P := by
  have he : f*(V-(9*U^2-U*H)) = X^37*(S+X^4*(U*R)) := by
    linear_combination h.quotient+U*hh
  obtain ⟨P,hp⟩ := (xpow_cancel (q := 37) (g := V-(9*U^2-U*H)) (unit_zero h.f0)).mp
    (show X^37 ∣ f*(V-(9*U^2-U*H)) from ⟨_,he⟩)
  rw [hp,mul_left_comm] at he
  refine ⟨P,?_,hp⟩
  rw [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) he]
  exact ⟨-(U*R),by ring⟩

end J2.Octuple380
