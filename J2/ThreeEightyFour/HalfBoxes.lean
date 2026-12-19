module

public import J2.ThreeEightyFour.HalfExtract
public import J2.Check.BoxLayers
public import J2.Check.BoxBatch

/-! # Weighted layer certificates for the two terminal tests -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good Check.Box

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

structure Chart where
  weight : ℕ
  left : Form
  right : Form
  first : Form
  second : Form
  freeY : Bool
  freeZ : Bool
  low : Check.Packed.Codes
  high : Check.Packed.Codes

def Failure (x y z t : K) : Prop :=
  x = 0 ∨ x*z = 16*y^2 ∧ x^2*t = 5*y^3

def Bad (S : K[X]) := Failure (S.coeff 12) (S.coeff 13) (S.coeff 14) (S.coeff 15)

namespace Chart

def pick (c : Chart) (n : ℕ) : Form :=
  .code (Code.layer c.weight n c.low)

def gap (c : Chart) (n : ℕ) (f : Form) : Form :=
  Form.code (Code.layer c.weight n c.high) - f

def equations (c : Chart) : List Form :=
  let x := c.pick 12
  let y := c.pick 13
  let z := c.pick 14
  let t := c.pick 15
  [c.gap 19 c.first, c.gap 38 c.second,
    x*(x*z-16*y.power 2), x*((x.power 2)*t-5*y.power 3),
    if c.freeY then 0 else .snd, if c.freeZ then 0 else .third]

def secondList (c : Chart) := Form.third::c.equations
def thirdList (c : Chart) := Form.snd::c.secondList

def lowTest (c : Chart) := c.left.power 13 * c.right.power 10 - Form.code c.low
def highTest (c : Chart) := c.left.power 11 * c.right.power 7 - Form.code c.high

structure Valid (c : Chart) (K : Type*) [Field K] : Prop where
  low : ∀ e : Env K, Form.eval e c.lowTest = 0
  high : ∀ e : Env K, Form.eval e c.highTest = 0
  solve : ∀ e : Env K, Zeroes e c.equations → e.x = 0 ∧ e.y = 0 ∧ e.z = 0

theorem deduce {e : Env K} {l : List Form} {s : Size} {n m : ℕ} {v : Form} {u : List Form}
    (h : Zeroes e l) (hc : Form.test s 19 n (v.power m - dot l u) = true) :
    Form.eval e v = 0 := by
  have he := Form.verified e (by decide : 0 < 19) (by decide) hc
  rw [Form.eval_sub,h.dot_zero,sub_zero,Form.eval_power] at he
  exact eq_zero_of_pow_eq_zero he

end Chart

omit [CharP K 19] in
theorem Chart.force [Infinite K] {q : Chart} (v : q.Valid K) (e : Env K)
    (ha : ∀ t, A.eval t = Form.eval (Code.scale e q.weight t) q.left)
    (ht : ∀ t, T.eval t = Form.eval (Code.scale e q.weight t) q.right)
    (hy : q.freeY = false → e.y = 0) (hz : q.freeZ = false → e.z = 0)
    (h₁ : (A^11*T^7).coeff 19 = Form.eval e q.first)
    (h₂ : (A^11*T^7).coeff 38 = Form.eval e q.second)
    (bad : Bad (A^13*T^10)) : e.x = 0 ∧ e.y = 0 ∧ e.z = 0 := by
  have hh (n : ℕ) : (A^11*T^7).coeff n = Code.val e (Code.layer q.weight n q.high) := by
    apply Code.layer_value
    intro t
    have he := v.high (Code.scale e q.weight t)
    rw [Chart.highTest,Form.eval_sub,sub_eq_zero,Form.eval_mul,Form.eval_power,Form.eval_power] at he
    rw [eval_mul,eval_pow,eval_pow,ha,ht]
    exact he
  have hl (n : ℕ) : (A^13*T^10).coeff n = Form.eval e (q.pick n) := by
    apply Code.layer_value
    intro t
    have he := v.low (Code.scale e q.weight t)
    rw [Chart.lowTest,Form.eval_sub,sub_eq_zero,Form.eval_mul,Form.eval_power,Form.eval_power] at he
    rw [eval_mul,eval_pow,eval_pow,ha,ht]
    exact he
  apply v.solve
  refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩
  · rw [Chart.gap,Form.eval_sub,sub_eq_zero,← h₁,hh]; rfl
  · rw [Chart.gap,Form.eval_sub,sub_eq_zero,← h₂,hh]; rfl
  · simp only [Form.eval_mul,Form.eval_sub,Form.eval_power,← hl]
    rw [Form.eval_ofNat]
    norm_num
    rcases bad with h|⟨h,_⟩
    · exact .inl h
    exact .inr (sub_eq_zero.mpr h)
  · simp only [Form.eval_mul,Form.eval_sub,Form.eval_power,← hl]
    rw [Form.eval_ofNat]
    norm_num
    rcases bad with h|⟨_,h⟩
    · exact .inl h
    exact .inr (sub_eq_zero.mpr h)
  · split
    · rw [Form.eval_ofNat,Nat.cast_zero]
    next h => exact hy (by simpa using h)
  split
  · rw [Form.eval_ofNat,Nat.cast_zero]
  next h => exact hz (by simpa using h)

end J2.ThreeEightyFour.Half
