module

public import J2.ThreeNinetyOne.FourRows

/-! # A homogeneous basis at the two marked roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.FourPair
open Polynomial

variable {K : Type*} [Field K]

/-- A degree-n homogeneous polynomial evaluated at two linear factors. -/
def form (u v : K[X]) : ℕ → (ℕ → K) → K[X]
  | 0, A => C (A 0)
  | n+1, A => C (A 0)*v^(n+1)+u*form u v n (fun i => A (i+1))

variable {a b : K} {A B : ℕ → K} {n : ℕ} {P Q : K[X]}

theorem form_left (a b : K) (n : ℕ) (A : ℕ → K) :
    (form (X-C a) (X-C b) n A).eval a = A 0*(a-b)^n := by
  cases n <;> simp [form]

theorem form_right (a b : K) (n : ℕ) (A : ℕ → K) :
    (form (X-C a) (X-C b) n A).eval b = A n*(b-a)^n := by
  induction n generalizing A with
  | zero => simp [form]
  | succ n ih =>
    rw [form,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_C,sub_self,
      zero_pow (by omega),mul_zero,zero_add,eval_mul,ih,eval_sub,eval_X,eval_C,pow_succ]
    ring

theorem form_exists (hn : a ≠ b) (hd : P.natDegree ≤ n) :
    ∃ A : ℕ → K, P = form (X-C a) (X-C b) n A := by
  induction n generalizing P with
  | zero => exact ⟨fun _ => P.coeff 0,eq_C_of_natDegree_eq_zero (by omega)⟩
  | succ n ih =>
    let c := P.eval a/(a-b)^(n+1)
    have hc : c*(a-b)^(n+1) = P.eval a := div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn))
    have hu : X-C a ∣ P-C c*(X-C b)^(n+1) := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot.def,hc]
    obtain ⟨R,hR⟩ := hu
    have hr : R.natDegree ≤ n := by
      by_cases he : R = 0
      · simp [he]
      have ht := natDegree_sub_le P (C c*(X-C b)^(n+1))
      rw [hR,natDegree_mul (monic_X_sub_C _).ne_zero he,natDegree_X_sub_C] at ht
      have hw := natDegree_C_mul_le c ((X-C b)^(n+1))
      rw [natDegree_pow,natDegree_X_sub_C] at hw
      omega
    obtain ⟨A,rfl⟩ := ih hr
    refine ⟨fun i => Nat.casesOn i c A,?_⟩
    exact sub_eq_iff_eq_add'.mp hR

theorem form_zero (hn : a ≠ b) (he : form (X-C a) (X-C b) n A = 0) :
    ∀ i ≤ n, A i = 0 := by
  induction n generalizing A with
  | zero =>
    intro i hi
    rw [show i = 0 by omega]
    exact C_injective (he.trans (map_zero C).symm)
  | succ n ih =>
    have hz := form_left a b (n+1) A
    rw [he,eval_zero] at hz
    have h₀ := (mul_eq_zero.mp hz.symm).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr hn))
    rw [form,h₀,map_zero,zero_mul,zero_add] at he
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i => exact ih ((mul_eq_zero.mp he).resolve_left (monic_X_sub_C a).ne_zero) i (by omega)

theorem chart (hn : a ≠ b) (hd : P.natDegree ≤ 4) (hp : P.eval a ≠ 0) :
    ∃ (c : K) (A : ℕ → K), c ≠ 0 ∧ A 0 = 1 ∧
      P = C c*form (X-C a) (X-C b) 4 A ∧ A 4 = P.eval b/P.eval a := by
  let c := P.eval a/(a-b)^4
  have hc : c ≠ 0 := div_ne_zero hp (pow_ne_zero _ (sub_ne_zero.mpr hn))
  obtain ⟨A,hA⟩ := form_exists hn ((natDegree_C_mul_le c⁻¹ P).trans hd)
  have he : P = C c*form (X-C a) (X-C b) 4 A := by
    rw [← hA,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have ht := congrArg (eval a) he
  rw [eval_mul,eval_C,form_left] at ht
  have h₀ : A 0 = 1 := by
    unfold c at ht
    field_simp [sub_ne_zero.mpr hn] at ht
    exact ht.symm
  refine ⟨c,A,hc,h₀,he,?_⟩
  rw [he,eval_mul,eval_mul,form_left,form_right,h₀,eval_C,eval_C,eq_div_iff (by simp [hc,sub_ne_zero.mpr hn])]
  ring

theorem derivative_form (a b : K) (A : ℕ → K) :
    let u := X-C a
    let v := X-C b
    u*v*derivative (form u v 4 A) = 4*u*form u v 4 A +
      (v-u)*form u v 4 (fun i => i*A i) := by
  simp only [form,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_sub,
    derivative_X,sub_zero,zero_mul,mul_zero,mul_one,zero_add,add_zero]
  norm_num [map_ofNat]
  ring

def residual (A B : ℕ → K) : ℕ → K
  | 1 => 13*A 1+8*B 1+112
  | 2 => 7*A 1*B 1+12*A 2+2*B 2-392
  | 3 => A 1*B 2+6*A 2*B 1+11*A 3-4*B 3+784
  | 4 => -5*A 1*B 3+5*A 3*B 1+10*A 4-980-10*B 4
  | 5 => -11*A 1*B 4-6*A 2*B 3-A 3*B 2+4*B 1*A 4+784
  | 6 => -12*A 2*B 4-7*A 3*B 3-2*B 2*A 4-392
  | 7 => -13*A 3*B 4-8*B 3*A 4+112
  | 8 => -14*(A 4*B 4+1)
  | _ => 0

set_option maxHeartbeats 1200000 in
theorem expand_rows (u v : K[X]) (hA : A 0 = 1) (hB : B 0 = 1) :
    14*form u v 4 A*form u v 4 B -
      form u v 4 (fun i => i*A i)*form u v 4 B -
      6*form u v 4 A*form u v 4 (fun i => i*B i) - 14*(v-u)^8 =
      form u v 8 (residual A B) := by
  norm_num [form,residual,hA,hB,map_ofNat]
  ring

def bracket (a b : K) (P Q : K[X]) :=
  let u := X-C a
  let v := X-C b
  14*(u+v)*P*Q-u*v*(derivative P*Q+6*P*derivative Q)

theorem bracket_form (a b c d : K) (hA : A 0 = 1) (hB : B 0 = 1) :
    let u := X-C a
    let v := X-C b
    bracket a b (C c*form u v 4 A) (C d*form u v 4 B) =
      C (c*d)*(v-u)*(form u v 8 (residual A B)+14*(v-u)^8) := by
  dsimp only [bracket]
  rw [← expand_rows _ _ hA hB,map_mul C,derivative_C_mul,derivative_C_mul]
  linear_combination -C c*C d*(form (X-C a) (X-C b) 4 B)*derivative_form a b A -
    6*C c*C d*(form (X-C a) (X-C b) 4 A)*derivative_form a b B

theorem read [CharZero K] (hn : a ≠ b) (hA : A 0 = 1) (hB : B 0 = 1)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (he : bracket a b (C c*form (X-C a) (X-C b) 4 A)
      (C d*form (X-C a) (X-C b) 4 B) = 1) :
    System (A 1) (A 2) (A 3) (A 4) (B 1) (B 2) (B 3) (B 4) := by
  have ha : 14*(a-b)*(c*(a-b)^4)*(d*(a-b)^4) = 1 := by
    have h := congrArg (eval a) he
    simpa [bracket,form_left,hA,hB] using h
  rw [bracket_form a b c d hA hB,show X-C b-(X-C a) = C (a-b) by rw [map_sub]; ring] at he
  have ht := congrArg (C : K →+* K[X]) ha
  simp only [map_mul,map_one,map_pow,map_ofNat] at ht
  have hz : form (X-C a) (X-C b) 8 (residual A B) = 0 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hd) (sub_ne_zero.mpr hn)))
    rw [map_mul,map_mul]
    rw [map_mul] at he
    linear_combination he-ht
  have h := form_zero hn hz
  refine ⟨h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h 6 (by decide),h 7 (by decide),?_⟩
  have h₈ : -14*(A 4*B 4+1) = 0 := h 8 (by decide)
  linear_combination -h₈/14

theorem eliminate [CharZero K] (hn : a ≠ b) (hp : P.natDegree ≤ 4) (hq : Q.natDegree ≤ 4)
    (he : bracket a b P Q = 1) :
    Check.Horner.val (P.eval b/P.eval a) constraint = 0 := by
  have ha := congrArg (eval a) he
  simp [bracket] at ha
  have h₁ : P.eval a ≠ 0 := by intro hz; simp [hz] at ha
  have h₂ : Q.eval a ≠ 0 := by intro hz; simp [hz] at ha
  obtain ⟨c,A,hc,hA,hP,ht⟩ := chart hn hp h₁
  obtain ⟨d,B,hd,hB,hQ,_⟩ := chart hn hq h₂
  rw [hP,hQ] at he
  rw [← ht]
  exact (read hn hA hB hc hd he).elim

end J2.ThreeNinetyOne.FourPair
