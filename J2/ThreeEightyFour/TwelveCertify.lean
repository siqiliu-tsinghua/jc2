module

public import J2.ThreeEightyFour.TwelveWindow
public import J2.Check.BoxForm

/-! # Kernel checks of the twelve leading coefficients and the five remaining cells -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve.Window
open Check.Box Check.Box.Form

variable {K : Type*} [Field K]

variable (e : Env K)

@[simp] theorem lit0 : eval e 0 = 0 := by rw [Form.eval_ofNat]; norm_num
@[simp] theorem lit1 : eval e 1 = 1 := by rw [Form.eval_ofNat]; norm_num
@[simp] theorem lit2 : eval e 2 = 2 := by rw [Form.eval_ofNat]; norm_num
@[simp] theorem lit3 : eval e 3 = 3 := by rw [Form.eval_ofNat]; norm_num
@[simp] theorem lit7 : eval e 7 = 7 := by rw [Form.eval_ofNat]; norm_num

theorem eval_shift (q : ℕ → Form) (n i : ℕ) :
    eval e (shift q n i) = shift (fun j => eval e (q j)) n i := by
  unfold shift
  split <;> simp

theorem eval_row (a b d : Form) (q : ℕ → Form) :
    (fun i => eval e (row a b d q i)) =
      row (eval e a) (eval e b) (eval e d) (fun i => eval e (q i)) := by
  funext i
  simp [row,eval_shift]

theorem eval_slope (a b : Form) (q : ℕ → Form) :
    (fun i => eval e (slope a b q i)) =
      slope (eval e a) (eval e b) (fun i => eval e (q i)) := by
  funext i
  simp [slope,eval_shift]

def scalar (n : ℕ) : Form := .int n

theorem eval_gate (a b d x y z : Form) (q : ℕ → Form) (i : ℕ) :
    eval e (gate scalar a b d x y z q i) =
    gate Nat.cast (eval e a) (eval e b) (eval e d) (eval e x) (eval e y) (eval e z)
      (fun j => eval e (q j)) i := by
  simp only [gate,eval_sub,eval_add,eval_mul,lit7,lit2]
  rw [congrFun (eval_slope ..) i,congrFun (eval_row ..) i,congrFun (eval_row ..) i]
  simp only [eval_row,eval_slope,scalar,eval_mul,eval_int,Int.cast_natCast]

def complete (q : ℕ → Form) (i : ℕ) : Form :=
  if i < 12 then q i else if i = 12 then 1 else 0

def goal (h₄ h₃ h₂ h₁ h₀ : Form) : ℕ → Form
  | 0 => h₀
  | 1 => h₁
  | 2 => h₂
  | 3 => h₃
  | 4 => h₄
  | _ => 0

def test (x y z : Form) (q : ℕ → Form) (h₄ h₃ h₂ h₁ h₀ : Form) : Bool :=
  (List.range 17).all fun i => Form.test (19,10,6) 31 11000
    (gate scalar .fst .snd .third x y z (complete q) i - goal h₄ h₃ h₂ h₁ h₀ i)

theorem verify [CharP K 31] {x y z : Form} {q : ℕ → Form} {h₄ h₃ h₂ h₁ h₀ : Form}
    (g : System31 (cubic e.x e.y e.z) (cubic (eval e x) (eval e y) (eval e z)))
    (ht : test x y z q h₄ h₃ h₂ h₁ h₀ = true) :
    eval e h₄ = 0 ∧ eval e h₃ = 0 ∧ eval e h₂ = 0 ∧ eval e h₁ = 0 ∧ eval e h₀ ≠ 0 := by
  obtain ⟨M,c,r⟩ := g.origin
  have he (i : ℕ) (hi : i < 17) :
      gate Nat.cast e.x e.y e.z (eval e x) (eval e y) (eval e z)
        (fun j => eval e (complete q j)) i = eval e (goal h₄ h₃ h₂ h₁ h₀ i) := by
    have hv := Form.verified e (p := 31) (by decide) (by decide)
      ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))
    rw [eval_sub,sub_eq_zero,eval_gate] at hv
    exact hv
  have hm : M.coeff = fun j => eval e (complete q j) := by
    apply unique r
    · simp [complete]
    · intro i hi
      simp [complete,not_lt.mpr hi.le,ne_of_gt hi]
    · intro i hi
      rw [he _ (by omega)]
      simp [goal]
  have h (i : ℕ) (hi : i < 17) : eval e (goal h₄ h₃ h₂ h₁ h₀ i) = if i = 0 then c else 0 := by
    rw [← he i hi,← hm,at_coeff r]
  exact ⟨h 4 (by decide),h 3 (by decide),h 2 (by decide),h 1 (by decide),
    (show eval e h₀ = c from h 0 (by decide)) ▸ r.cn⟩

end J2.ThreeEightyFour.Twelve.Window
