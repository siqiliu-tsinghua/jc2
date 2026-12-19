module

public import J2.ThreeEightyFour.QuinticCoordinates

/-! # Nonzero cubic coefficient of the original leading polynomial -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

variable [CharP K 43]
namespace Fit

def env (f : K[X]) (z : K) : Env K :=
  ⟨third f 2,third f 3,third f 4,z⟩

theorem gaps {F H : ℕ → Form} {e : Env K} (h : Profile f G t u)
    (hF : ∀ i, Form.eval e (F i) = third f i) (hH : Form.eval e (H 0) = 1)
    (ht : ∀ i : Fin 8, Form.test (6,4,3) 43 72 (step 6 (i.val+1) F H) = true) :
    Zeroes e [H 6,H 7,H 8] := by
  have hh := matches_at h.f0 h.g0 h.fs h.pair (by decide : 3*8 < 27)
    (by decide) hF hH ht
  have hz (i : ℕ) (hl : 6 ≤ i) (hr : i ≤ 8) : Form.eval e (H i) = 0 := by
    rw [hh i hr,third,coeff_eq_zero_of_natDegree_lt (h.dg.trans_lt (by omega))]
  exact ⟨hz 6 (by decide) (by decide),hz 7 (by decide) (by decide),
    hz 8 (by decide) (by decide),trivial⟩

theorem linear_ne (h : Profile f G t u) : f.coeff 3 ≠ 0 := by
  intro he
  let e := env f 0
  have hF (i : ℕ) : Form.eval e (f0 i) = third f i := by
    by_cases hi : i ≤ 4
    · interval_cases i <;> simp [e,env,third,f0,h.f0,he] <;>
        rw [Form.eval_ofNat] <;> norm_num
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+5 := ⟨i-5,by omega⟩
      rw [third,coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by omega))]
      change Form.eval e 0 = 0
      rw [Form.eval_ofNat,Nat.cast_zero]
  have hg : Zeroes e gaps0 :=
    gaps h hF (by rw [g0,Form.eval_ofNat,Nat.cast_one]) check_g0
  have hr := hg.infer_rows (by decide) (by decide) nilCheck
  have hm : Form.eval e (.power .fst 7) = 0 ∧ Form.eval e (.power .snd 5) = 0 ∧
      Form.eval e (.power .third 4) = 0 ∧ True := hr
  simp only [Form.eval_power,Form.eval_fst,Form.eval_snd,Form.eval_third] at hm
  have hb : f.coeff 6 = 0 := eq_zero_of_pow_eq_zero hm.1
  have hc : f.coeff 9 = 0 := eq_zero_of_pow_eq_zero hm.2.1
  have hd : f.coeff 12 = 0 := eq_zero_of_pow_eq_zero hm.2.2.1
  apply h.nontrivial
  ext i
  by_cases hi : i ≤ 12
  · interval_cases i <;> first
    | solve | simp [coeff_one,h.f0,he,hb,hc,hd]
    | rw [h.fs _ (by decide),coeff_one,ite_eq_right (by decide)]
  · rw [coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by omega)),coeff_one,
      ite_eq_right (by omega)]

omit [CharP K 43] in
theorem regular (h : Profile f G t u) (ha : f.coeff 3 = 1) (z : K)
    (i : ℕ) : Form.eval (env f z) (f1 i) = third f i := by
  by_cases hi : i ≤ 4
  · interval_cases i <;> simp [env,third,f1,h.f0,ha] <;>
      rw [Form.eval_ofNat] <;> norm_num
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+5 := ⟨i-5,by omega⟩
    rw [third,coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by omega))]
    change Form.eval (env f z) 0 = 0
    rw [Form.eval_ofNat,Nat.cast_zero]

end Fit

theorem Profile.normalize [IsAlgClosed K] (h : Profile f G t u) :
    ∃ z : K, z ≠ 0 ∧ (Good.dilate z f).coeff 3 = 1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff 3)⁻¹ (by decide : 0 < 3)
  refine ⟨z,fun he => ?_,by rw [coeff_dilate,hz,mul_inv_cancel₀ (Fit.linear_ne h)]⟩
  simp [he] at hz
  exact Fit.linear_ne h hz.symm

end J2.ThreeEightyFour.Quintic
