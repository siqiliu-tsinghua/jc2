module

public import J2.Check.BoxBatch

/-! # Power tables of a coordinate modulo polynomial relations

A row of a table certifies multiplication by the first coordinate.
Its representative can use all four variables. Thus the test sizes
need only accommodate one multiplication, regardless of the exponent.
-/

@[expose] public section
namespace J2.Check.Box

variable {K : Type*} [Field K] {p n : ℕ} {s : Size} {e : Env K}
  {a : K} {f : Form} {fs : List Form} {l r : Rows}

def walk (s : Size) (p n : ℕ) (fs : List Form) : Form → Rows → Bool
  | _, [] => true
  | u, (v,cs)::rs => Form.test s p n (.fst*u-v-dot fs cs) && walk s p n fs v rs

def finish : Form → Rows → Form
  | u, [] => u
  | _, (v,_)::rs => finish v rs

theorem walk_append (h : walk s p n fs f l = true)
    (k : walk s p n fs (finish f l) r = true) :
    walk s p n fs f (l++r) = true := by
  induction l generalizing f with
  | nil => exact k
  | cons a l ih =>
    obtain ⟨v,cs⟩ := a
    rw [walk,Bool.and_eq_true] at h
    rw [List.cons_append,walk,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 k⟩

def Powers (e : Env K) : K → List Form → Prop
  | _, [] => True
  | b, u::us => Form.eval e u = b ∧ Powers e (b*e.x) us

variable [CharP K p]

theorem Zeroes.powers (hz : Zeroes e fs) (hp : 0 < p) (hq : p ≤ 256)
    (h : walk s p n fs f l = true) : Powers e (Form.eval e f) (f::l.map Prod.fst) := by
  induction l generalizing f with
  | nil => exact ⟨rfl,trivial⟩
  | cons a l ih =>
    obtain ⟨v,cs⟩ := a
    rw [walk,Bool.and_eq_true] at h
    have hc := Form.verified e hp hq h.1
    rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_fst,hz.dot_zero,
      sub_zero,sub_eq_zero,mul_comm] at hc
    exact ⟨rfl,hc.symm ▸ ih h.2⟩

namespace Form

/-- Read the base-64 digits of a univariate coefficient vector. -/
def series : ℕ → ℕ → Form
  | 0, _ => 0
  | j+1, i => .int (i%64 : ℕ) + .fst*series j (i/64)

def project : List Form → ℕ → Form
  | [], _ => 0
  | u::us, i => .int (i%64 : ℕ)*u + project us (i/64)

theorem project_eval (h : Powers e a fs) (i : ℕ) :
    eval e (project fs i) = a*eval e (series fs.length i) := by
  induction fs generalizing a i with
  | nil => rw [project,List.length_nil,series,eval_ofNat,Nat.cast_zero,mul_zero]
  | cons u us ih =>
    rw [Powers] at h
    rw [project,eval_add,eval_mul,h.1,ih h.2,List.length_cons,series,eval_add,eval_mul,eval_fst]
    ring

theorem readback (h : Powers e 1 fs) (hp : 0 < p) (hq : p ≤ 256) {i : ℕ}
    (ht : test s p n (project fs i-f) = true) :
    eval e (series fs.length i) = eval e f := by
  have hh := verified e hp hq ht
  rwa [eval_sub,project_eval h,one_mul,sub_eq_zero] at hh

end Form
end J2.Check.Box
