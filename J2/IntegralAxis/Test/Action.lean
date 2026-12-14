module

public import J2.IntegralAxis.Cases
public import J2.Check.Lanes.Form

/-! # Checking the three successive infinitesimal actions on coefficient sequences -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}

def num (i : ℕ) : Form := .int i

@[simp] theorem eval_num (e : Form.Env K) (i : ℕ) : (num i).eval e = (i:K) :=
  Int.cast_natCast i

def turn (k i : ℕ) (s u : Form) (Q : ℕ → Form) : ℕ → Form
  | 0 => num i*s*Q 0
  | n+1 => (num i-num (n+1))*s*Q (n+1)+(num k-num n)*u*Q n

def cubic (k : ℕ) (s u : Form) (Q : ℕ → Form) :=
  turn k (2*k) s u (turn k k s u (turn k 0 s u Q))

def Known (e : Form.Env K) (n : ℕ) (Q : ℕ → Form) (φ : Polynomial K) :=
  ∀ i, i < n → (Q i).eval e = φ.coeff i

theorem Known.less (h : Known e n Q φ) (hi : i ≤ n) : Known e i Q φ :=
  fun j hj => h j (hj.trans_le hi)

theorem Known.diff (h : Known e n Q φ) (k i : ℕ) (s u : Form) :
    (turn k i s u Q n).eval e - (spin k i (s.eval e) (u.eval e) φ).coeff n =
    ((i:K)-n)*s.eval e*((Q n).eval e-φ.coeff n) := by
  cases n with
  | zero => simp [turn]; ring
  | succ n =>
    rw [turn,spin_coeff]
    simp only [Form.eval_add,Form.eval_mul,Form.eval_sub,eval_num,Nat.cast_succ,h n (by omega)]
    ring

theorem Known.turn (h : Known e n Q φ) (k i : ℕ) (s u : Form) :
    Known e n (turn k i s u Q) (spin k i (s.eval e) (u.eval e) φ) := by
  intro j hj
  have ht := (h.less hj.le).diff k i s u
  rw [h j hj,sub_self,mul_zero] at ht
  exact sub_eq_zero.mp ht

theorem Known.cubic_diff (h : Known e n Q φ) (k : ℕ) (s u : Form) :
    (cubic k s u Q n).eval e - (cubeFlow k (s.eval e) (u.eval e) φ).coeff n =
    -(n:K)*((k:K)-n)*(2*k-n)*(s.eval e)^3*((Q n).eval e-φ.coeff n) := by
  have hl := ((h.turn k 0 s u).turn k k s u).diff k (2*k) s u
  rw [(h.turn k 0 s u).diff,h.diff] at hl
  push_cast at hl
  rw [cubic,cubeFlow,hl]
  ring

def residual (k : ℕ) (s u a b c : Form) (Q : ℕ → Form) (n : ℕ) :=
  cubic k s u Q (n+1)+num (n+2)*a*Q (n+2)+num (n+1)*b*Q (n+1)-
    (num k-num n)*c*Q n

theorem difference {S U A B C : Form}
    (h : Reduced k (S.eval e) (U.eval e) (A.eval e) (B.eval e) c f g φ)
    (he : Known e (n+1) Q φ) (hn : n < 2*k) :
    (residual k S U A B C Q n).eval e =
      (n+1:K)*(B.eval e-((k:K)-(n+1))*(2*k-(n+1))*(S.eval e)^3)*
        ((Q (n+1)).eval e-φ.coeff (n+1))+
      (n+2:K)*A.eval e*((Q (n+2)).eval e-φ.coeff (n+2))-
      ((k:K)-n)*(C.eval e-c)*φ.coeff n := by
  have h₁ := he.cubic_diff k S U
  have h₂ := h.step hn
  simp only [residual,Form.eval_add,Form.eval_mul,Form.eval_sub,eval_num,he n (by omega)]
  push_cast at h₁ ⊢
  linear_combination h₁+h₂

end J2.IntegralAxis.Test
