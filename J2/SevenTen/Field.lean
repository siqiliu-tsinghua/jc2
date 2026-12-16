module

public import J2.Check.Lanes.BundleJet

/-! # The two normalizations of the degree-seven input over characteristic 73 -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Check Check.Lanes Polynomial

def input (t : ℕ) : ℕ → Bundle
  | 0 => 1
  | 1 => .form (.int (5*t))
  | 2 => .form .fst
  | 3 => .form .snd
  | n+4 => .form (.input n)

def env {K : Type*} [Field K] (f : Polynomial K) : Form.Env K :=
  ⟨f.coeff 2, f.coeff 3, fun i => f.coeff (i+4)⟩

variable {K : Type*} [Field K] {f g : Polynomial K} {t : ℕ}

theorem input_ok (h₀ : f.coeff 0 = 1) (h₁ : f.coeff 1 = 5*t)
    (i : ℕ) (hi : i ≤ 7) : Bundle.eval (env f) (input t i) = f.coeff i := by
  match i with
  | 0 => rw [input,Bundle.eval_ofNat,Nat.cast_one,h₀]
  | 1 =>
    rw [input,Bundle.eval_form,Form.eval_int,h₁]
    push_cast
    rfl
  | 2 | 3 => rfl
  | n+4 =>
    rw [input,Bundle.eval_form,Form.eval_input _ (by omega)]
    rfl

variable [CharP K 73]

theorem checked {m q : ℕ} {G : ℕ → Tagged.Groups}
    (ht : Bundle.jetTest 73 7 m 5 q (input t) (fun i => .row (G i)) = true)
    (h : Good.Segment m 5 q f g) (hf : f.natDegree = 7) (h₁ : f.coeff 1 = 5*t)
    (hq : q ≤ 73) {i : ℕ} (hi : i < q) :
    Bundle.eval (env f) (.row (G i)) = g.coeff i :=
  Bundle.jet h (by decide) (by decide) hq (by decide) hf.le (input_ok h.f0 h₁) ht i hi

theorem gap {G : ℕ → Tagged.Groups}
    (ht : Bundle.jetTest 73 7 7 5 17 (input t) (fun i => .row (G i)) = true)
    (h : Good.Segment 7 5 17 f g) (hf : f.natDegree = 7) (h₁ : f.coeff 1 = 5*t)
    (hg : g.natDegree ≤ 10) {i : ℕ} (hi : 11 ≤ i) (hi' : i < 17) :
    Bundle.eval (env f) (.row (G i)) = 0 := by
  rw [checked (G := G) ht h hf h₁ (by decide) hi', coeff_eq_zero_of_natDegree_lt (by omega)]

end J2.SevenTen.Certificate
