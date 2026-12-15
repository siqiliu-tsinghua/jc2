module

public import J2.ElevenFive.System

/-! # Triangular uniqueness for a first-order GD operator over a commutative ring -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good

variable {R S : Type*} [CommRing R] [CommRing S]
    {f g p N Z W : R[X]} {c d a b : R} {i j k m n : ℕ}

theorem initial_prod (f : R[X]) (hg : X^i ∣ g) : (f*g).coeff i = f.coeff 0 * g.coeff i := by
  obtain ⟨u,rfl⟩ := hg
  rw [mul_left_comm,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

theorem euler_coeff (f : R[X]) (i : ℕ) : (X*derivative f).coeff i = i*f.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem initial_bracket (hf : f.coeff 0 = 1) (hg : X^i ∣ g) (m n : ℕ) :
    (bracket m n f g).coeff i = -((n:R)*i*g.coeff i) := by
  have hd : X^i ∣ X*derivative g := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [euler_coeff,X_pow_dvd_iff.mp hg j hj,mul_zero]
  rw [bracket,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,initial_prod _ hg,initial_prod _ hd,
    coeff_X_mul_zero,euler_coeff,hf]
  ring

theorem determine (hf : f.coeff 0 = 1) (hg : X^j ∣ g)
    (hu : ∀ i, j ≤ i → i < k → IsUnit ((a:R)+b*n*i))
    (he : X^k ∣ C a*(f*g)-C b*bracket m n f g) : X^k ∣ g := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i j with hj|hj
    · exact X_pow_dvd_iff.mp hg _ hj
    have hd : X^i ∣ g := X_pow_dvd_iff.mpr fun l hl => ih _ hl (hl.trans hi)
    have hr := X_pow_dvd_iff.mp he i hi
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,initial_prod _ hd,initial_bracket hf hd,
      hf,one_mul] at hr
    apply (hu _ hj hi).mul_left_cancel
    linear_combination hr

theorem eq_of_precision (hf : f.natDegree < k) (hg : g.natDegree < k)
    (he : X^k ∣ f-g) : f = g := by
  ext i
  rcases lt_or_ge i k with hi|hi
  · exact Agree.coeff he hi
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi),coeff_eq_zero_of_natDegree_lt (hg.trans_le hi)]

theorem cancel_Xpow (he : X^(i+j) ∣ X^j*f) : X^i ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro l hl
  rw [← coeff_X_pow_mul f j l]
  exact X_pow_dvd_iff.mp he _ (by omega)

theorem first_unit (hf : f.coeff 0 = 1) (he : X^i ∣ f*g) : X^i ∣ g := by
  apply determine (m := 0) (n := 0) (a := 1) (b := 0) hf (j := 0) (by simp)
  · simp
  simpa using he

theorem unit29 [CharP R 29] (hi : 0 < i) (hk : i < 29) : IsUnit (i:R) := by
  have h : IsUnit (i : ZMod 29) :=
    isUnit_iff_ne_zero.mpr (natCast_nonzero (p := 29) hi hk)
  simpa using h.map (ZMod.castHom (dvd_refl 29) R)

variable [CharP R 29] {P L U V : R[X]}

theorem unique_first (hf : f.coeff 0 = 1)
    (h₀ : N.coeff 0 = L.coeff 0) (h₂₅ : N.coeff 25 = L.coeff 25)
    (hn : N.natDegree ≤ 25) (hl : L.natDegree ≤ 25)
    (he : -bracket 7 3 f N = 7*(X^25*p))
    (hh : -bracket 7 3 f L = 7*(X^25*P)) : N = L ∧ p = P := by
  have hd : X^25 ∣ N-L := by
    apply determine (a := 0) (b := 1) (m := 7) (n := 3) hf (j := 1)
    · rw [pow_one,X_dvd_iff,coeff_sub,h₀,sub_self]
    · intro i hi hx
      rw [one_mul,zero_add]
      exact (unit29 (by decide : 0 < 3) (by decide)).mul (unit29 hi (by omega))
    have ht : bracket 7 3 f (N-L) = bracket 7 3 f N-bracket 7 3 f L := by
      simp only [bracket,map_sub]; ring
    rw [ht,map_zero,map_one,zero_mul,one_mul,zero_sub,neg_sub',he,hh]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have h : N = L := by
    apply eq_of_precision (k := 26) (by omega) (by omega)
    apply X_pow_dvd_iff.mpr
    intro i hi
    rcases lt_or_ge i 25 with hj|hj
    · exact X_pow_dvd_iff.mp hd _ hj
    rw [coeff_sub,show i = 25 by omega,h₂₅,sub_self]
  refine ⟨h,?_⟩
  rw [h,hh] at he
  ext i
  have ht := congrArg (fun f => coeff f (i+25)) he
  rw [coeff_ofNat_mul,coeff_ofNat_mul,coeff_X_pow_mul,coeff_X_pow_mul] at ht
  exact (unit29 (R := R) (by decide : 0 < 7) (by decide)).mul_left_cancel ht.symm

theorem unique_second (hf : f.coeff 0 = 1)
    (he : Agree 8 (obstruction f p Z c d) 0)
    (hh : Agree 8 (obstruction f p U c d) 0) : X^8 ∣ Z-U := by
  apply determine (a := 3*21) (b := 3) (m := 3) (n := 1) hf (j := 0) (by simp)
  · intro i _ hi
    have h₁ : IsUnit (3:R) := unit29 (by decide : 0 < 3) (by decide)
    have h₂ := unit29 (R := R) (by omega : 0 < 21+i) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat] at h₂
    rw [Nat.cast_one,mul_one,← mul_add]
    exact h₁.mul h₂
  have hx : X^8 ∣ obstruction f p U c d - obstruction f p Z c d := hh.trans he.symm
  convert hx using 1
  simp only [obstruction,bracket,map_sub,map_mul,map_ofNat]
  ring

end J2.ElevenFive
