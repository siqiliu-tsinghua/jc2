module

public import J2.SevenTen.Bracket

/-! # A nonzero slope at a root with two remaining units of multiplicity -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f S : K[X]} {q c : K} {k : ℕ}

/-- A two-point quadratic factor at a multiple root cannot be symmetric
about that root. Otherwise the odd coefficients of the clock never stop. -/
theorem asymmetric (h : Clock 2 3 f S c) (hk : 0 < k) (hr : f.rootMultiplicity 0 = k)
    (he : f = X^k*(X^2+C q)) : False := by
  have h₁ := (h.at_root (show f.IsRoot 0 by simp [he,zero_pow hk.ne'])).2
  rw [hr,← coeff_zero_eq_eval_zero,coeff_derivative] at h₁
  norm_num at h₁
  have hc := h.at_factor (k := k) (z := 0) (g := X^2+C q) (by simpa using he)
  simp only [map_zero,sub_zero,map_add,derivative_C,add_zero,derivative_X_pow] at hc
  have ht :
      C (2*(k:K)+4)*(X^2*S)+C (2*(k:K)*q)*S-C (3:K)*(X^3*derivative S)-
        C (3*q)*(X*derivative S) = C c*X^3+C (c*q)*X := by
    norm_num [map_mul,map_add,map_ofNat] at hc ⊢
    linear_combination hc
  have hg (i : ℕ) :
      (2*(k:K)+4-3*(i+1))*S.coeff (i+1)+(2*(k:K)-3*(i+3))*q*S.coeff (i+3) =
        if i = 0 then c else 0 := by
    have hh := congrArg (fun A : K[X] => A.coeff (i+3)) ht
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul S 2 (i+1),
      coeff_X_pow_mul (derivative S) 3 i,coeff_X_mul (derivative S) (i+2),coeff_derivative,
      coeff_X_pow,coeff_X,ite_eq_right (by omega : 1 ≠ i+3),mul_zero,add_zero] at hh
    simp only [show i+3 = 3 ↔ i = 0 by omega,show i+2+1 = i+3 from rfl] at hh
    push_cast at hh
    split <;> simp_all only [ite_true,ite_false] <;> linear_combination hh
  have hz (j : ℕ) : S.coeff (2*j+3) ≠ 0 := by
    induction j with
    | zero =>
      intro h₃
      have h₀ := hg 0
      norm_num [h₃] at h₀
      have hs : S.coeff 1 = 0 := by linear_combination (h₀-h₁)/4
      rw [hs,mul_zero] at h₁
      exact h.source h₁.symm
    | succ j ih =>
      intro h₃
      have hr' := hg (2*(j+1))
      rw [h₃,mul_zero,add_zero,ite_eq_right (by omega)] at hr'
      have ha := (mul_eq_zero.mp hr').resolve_right
        (show S.coeff (2*(j+1)+1) ≠ 0 by rw [show 2*(j+1)+1 = 2*j+3 by omega]; exact ih)
      have hn : 2*k+4 = 3*(2*(j+1)+1) := by exact_mod_cast sub_eq_zero.mp ha
      omega
  exact hz S.natDegree (coeff_eq_zero_of_natDegree_lt (by omega))

theorem slope (h : Clock 2 3 f S c) (hm : f.Monic)
    (hd : f.natDegree = k+2) (hk : 0 < k) (hr : f.rootMultiplicity 0 = k) :
    ∃ g, f = X^k*g ∧ g.eval 0 ≠ 0 ∧ (derivative g).eval 0 ≠ 0 := by
  obtain ⟨g,hg,hn⟩ := order_factor hm.ne_zero 0
  rw [hr,map_zero,sub_zero] at hg
  refine ⟨g,hg,hn,?_⟩
  have gm := (monic_X.pow k).of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  have gd : g.natDegree = 2 := by
    rw [hg,(monic_X.pow k).natDegree_mul gm,natDegree_X_pow] at hd
    omega
  intro hz
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hz
  norm_num at hz
  apply asymmetric (q := g.coeff 0) h hk hr
  rw [hg]
  congr 1
  ext i
  rw [coeff_add,coeff_X_pow,coeff_C]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl|rfl|rfl|hi
  · simp
  · simp [hz]
  · simpa [gd] using gm.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    split_ifs <;> first | omega | ring

theorem mother {P Q R : Plane K} {J : K} {γ : ℕ} (h : Frame P Q R f J γ) :
    ∃ q : K, q ≠ 0 ∧ entry P 0 50 = q^5 ∧ entry Q 0 70 = q^7 ∧ entry P 0 51 ≠ 0 := by
  obtain ⟨T,ht⟩ := h.clock
  obtain ⟨g,hg,hn,hd⟩ := slope ht h.monic h.degree (by decide) h.origin
  have ha : f^5 = X^50*g^5 := by rw [hg,mul_pow,← pow_mul]
  have hb : f^7 = X^70*g^7 := by rw [hg,mul_pow,← pow_mul]
  refine ⟨_,hn,?_,?_,?_⟩
  · rw [entry,← border_coeff,h.first,ha,coeff_X_pow_mul _ 50 0,coeff_zero_eq_eval_zero,eval_pow]
  · rw [entry,← border_coeff,h.second,hb,coeff_X_pow_mul _ 70 0,coeff_zero_eq_eval_zero,eval_pow]
  rw [entry,← border_coeff,h.first,ha,coeff_X_pow_mul _ 50 1]
  have hh : (derivative (g^5)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,derivative_pow]
    simp [hn,hd]
  simpa [coeff_derivative] using hh

end J2.SevenTen.Grid
