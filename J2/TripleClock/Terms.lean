module

public import J2.TripleClock.Rows
public import J2.Dense.Form

/-! # Checked coefficient formulas in the two chart parameters -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial J2.Dense

variable {K : Type*} [Field K] [CharP K 61] {t A : K} {e : ℕ} {R : K[X]}

structure Terms where
  v : Form
  w : Form
  p : Form
  q : Form
  c : Form
  z : Form
  f₁ : Form
  f₂ : Form
  g₁ : Form
  g₂ : Form
  g₃ : Form

def same (a b : Form) : Bool := Form.test 61 (a-b)

theorem same_ok (t A : K) {a b : Form} (h : same a b = true) :
    Form.eval t A 0 a = Form.eval t A 0 b := by
  apply sub_eq_zero.mp
  rw [← Form.eval_sub]
  exact Form.verified t A 0 (p := 61) (by decide) (by decide) h

omit [CharP K 61] in
@[simp] theorem zero_eval (t A : K) : Form.eval t A 0 0 = 0 := by
  rw [Form.eval_ofNat,Nat.cast_zero]

omit [CharP K 61] in
@[simp] theorem one_eval (t A : K) : Form.eval t A 0 1 = 1 := by
  rw [Form.eval_ofNat,Nat.cast_one]

namespace Terms

def check (x : Terms) (e : ℕ) : Bool :=
  let b := Form.var*Form.var + Form.int e
  let u := 11*(Form.var*Form.var + Form.int (-(e:ℤ)))
  let h := Form.var*(Form.var*Form.var*Form.var*Form.var + Form.int (-(e:ℤ)^2))
  same x.v (b*b) && same x.w (-(u*u)) &&
  same x.p (u*u*u*u*u) && same x.q (b*b*b*b*b) &&
  same x.c (2*Form.int e*Form.var*(x.v-x.w)*(x.v-x.w)) &&
  same x.z (h*h*h*h*h*h*h) &&
  same x.f₁ (-x.v-x.w) && same x.f₂ (x.v*x.w) &&
  same x.g₁ (x.f₁+Form.second*(x.p+x.q-x.c)) &&
  same x.g₂ (x.f₂+Form.second*(-x.p*x.w-x.q*x.v+x.c*(x.v+x.w))) &&
  same x.g₃ (-Form.second*x.c*x.v*x.w)

def first (x : Terms) : ℕ → Form
  | 0 => 1
  | 1 => x.f₁
  | 2 => x.f₂
  | _ => 0

def other (x : Terms) : ℕ → Form
  | 0 => 1
  | 1 => x.g₁
  | 2 => x.g₂
  | 3 => x.g₃
  | _ => 0

theorem sound {x : Terms} (hc : x.check e = true) (h : Chart t (e:K) A R) :
    Form.eval t A 0 x.z = (t*(t^4-(e:K)^2))^7 ∧
    Solution (fun j => Form.eval t A 0 (x.first j)) (fun j => Form.eval t A 0 (x.other j))
      (reflect 12 R).coeff := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hw⟩,hp⟩,hq⟩,hr⟩,hz⟩,hf⟩,hf'⟩,hg⟩,hg'⟩,hg''⟩ := hc
  replace hv := same_ok t A hv
  replace hw := same_ok t A hw
  replace hp := same_ok t A hp
  replace hq := same_ok t A hq
  replace hr := same_ok t A hr
  replace hz := same_ok t A hz
  replace hf := same_ok t A hf
  replace hf' := same_ok t A hf'
  replace hg := same_ok t A hg
  replace hg' := same_ok t A hg'
  replace hg'' := same_ok t A hg''
  have h11 : Form.eval t A 0 11 = 11 := by rw [Form.eval_ofNat]; norm_num
  have h2 : Form.eval t A 0 2 = 2 := by rw [Form.eval_ofNat]; norm_num
  simp only [Form.eval_add,Form.eval_mul,Form.eval_int,Form.eval_var,Form.eval_neg,
    h2,h11,Form.eval_sub,Form.eval_second,Int.cast_neg,Int.cast_pow,
    Int.cast_natCast] at hv hw hp hq hr hz hf hf' hg hg' hg''
  refine ⟨?_,?_⟩
  · rw [hz,show t*t*t*t+ -↑e^2 = t^4-(e:K)^2 by ring]
    ring
  have hv' : Form.eval t A 0 x.v = leftRoot t (e:K) := by rw [hv,leftRoot]; ring
  have hw' : Form.eval t A 0 x.w = rightRoot t (e:K) := by rw [hw,rightRoot]; ring
  have hp' : Form.eval t A 0 x.p = (11*(t^2-(e:K)))^5 := by rw [hp]; ring
  have hq' : Form.eval t A 0 x.q = (t^2+(e:K))^5 := by rw [hq]; ring
  have hr' : Form.eval t A 0 x.c = 2*e*t*(leftRoot t (e:K)-rightRoot t (e:K))^2 :=
    by rw [hr,hv',hw']; ring
  have hf₀ : (fun j => Form.eval t A 0 (x.first j)) =
      baseSeq (leftRoot t (e:K)) (rightRoot t (e:K)) := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | _+4 =>
      simp [first,baseSeq,coeffs,hf,hf',hv',hw']
  have hg₀ : (fun j => Form.eval t A 0 (x.other j)) =
      lightSeq (leftRoot t (e:K)) (rightRoot t (e:K)) ((11*(t^2-(e:K)))^5)
        ((t^2+(e:K))^5) (2*e*t*(leftRoot t (e:K)-rightRoot t (e:K))^2) A := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | _+4 =>
      simp [other,lightSeq,coeffs,hg,hg',hg'',hf,hf',hv',hw',hp',hq',hr']
  rw [hf₀,hg₀]
  exact h.solution

end Terms

end J2.TripleClock
