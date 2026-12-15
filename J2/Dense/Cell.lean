module

public import J2.Dense.Index

/-! # Kernel checks for packed polynomials in three variables -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x y z u v : K} {i j d e a b m n p : ℕ}
    {f g : Polynomial ℕ}

structure Cell where
  code : ℕ
  mass : ℕ
  dx : ℕ
  dy : ℕ

namespace Cell

def mono (i a : ℕ) : Cell := ⟨a*base^i,a,i%width,level i⟩
def lit (a : ℕ) : Cell := ⟨a,a,0,0⟩
def fst : Cell := ⟨base,1,1,0⟩
def plus (A B : Cell) : Cell :=
  ⟨A.code+B.code,A.mass+B.mass,max A.dx B.dx,max A.dy B.dy⟩
def prod (A B : Cell) : Cell :=
  ⟨A.code*B.code,A.mass*B.mass,A.dx+B.dx,A.dy+B.dy⟩

def test (p : ℕ) (A : Cell) : Bool :=
  A.dx < width && A.dy < height && A.mass < base && Check.Lanes.fast p 32768 A.code

variable {A B : Cell}

def Encodes (x y z : K) (A : Cell) (u : K) : Prop :=
  A.dx < width → A.dy < height → ∃ f : Polynomial ℕ,
    f.eval base = A.code ∧ f.eval 1 = A.mass ∧ Represents x y z A.dx A.dy f u

theorem mono_ok (x y z : K) (i n : ℕ) : Encodes x y z (mono i n) (n*point x y z i) := by
  intro _ _
  refine ⟨monomial i n,?_,?_,.atom _ _ le_rfl le_rfl⟩ <;>
    simp [mono,← C_mul_X_pow_eq_monomial]

theorem lit_ok (x y z : K) (n : ℕ) : Encodes x y z (lit n) n := by
  have he : mono 0 n = lit n := by simp [mono,lit,level]
  simpa [he,point,level] using mono_ok x y z 0 n

theorem fst_ok (x y z : K) : Encodes x y z fst x := by
  have he : mono 1 1 = fst := by rfl
  simpa [he,point,width,height,level] using mono_ok x y z 1 1

theorem yz_ok (x y z : K) (j k : ℕ) (hj : j < height) :
    Encodes x y z (mono (width*(j+height*k)) 1) (y^j*z^k) := by
  simpa [point,level,Nat.mul_div_cancel_left _ (by decide : 0 < width),
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < height),
    Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj] using mono_ok x y z (width*(j+height*k)) 1

theorem Encodes.add (h : Encodes x y z A u) (g : Encodes x y z B v) :
    Encodes x y z (plus A B) (u+v) := by
  intro h₁ h₂
  obtain ⟨f,hf,mf,rf⟩ := h (max_lt_iff.mp h₁).1 (max_lt_iff.mp h₂).1
  obtain ⟨q,hq,mq,rq⟩ := g (max_lt_iff.mp h₁).2 (max_lt_iff.mp h₂).2
  refine ⟨f+q,?_,?_,.plus (rf.mono (le_max_left ..) (le_max_left ..))
    (rq.mono (le_max_right ..) (le_max_right ..))⟩
  · rw [Polynomial.eval_add,hf,hq]; rfl
  rw [Polynomial.eval_add,mf,mq]; rfl

theorem Encodes.mul (h : Encodes x y z A u) (g : Encodes x y z B v) :
    Encodes x y z (prod A B) (u*v) := by
  intro h₁ h₂
  change A.dx+B.dx < width at h₁
  change A.dy+B.dy < height at h₂
  obtain ⟨f,hf,mf,rf⟩ := h (by omega) (by omega)
  obtain ⟨q,hq,mq,rq⟩ := g (by omega) (by omega)
  refine ⟨f*q,?_,?_,rf.mul rq h₁ h₂⟩
  · rw [Polynomial.eval_mul,hf,hq]; rfl
  rw [Polynomial.eval_mul,mf,mq]; rfl

theorem Encodes.zero [CharP K p] (h : Encodes x y z A u) (hp : p ≤ 64)
    (he : test p A = true) : u = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h he.1.1.1 he.1.1.2
  have hz := h₃.value
  rw [Check.Lanes.zero_map (p := p) (by rw [h₂]; exact he.1.2)
    (by rw [h₁]; exact Check.Lanes.fast_ok hp he.2 : divisible p 32768 _ = true),
    sum_zero_index] at hz
  exact hz.symm

end Cell

end J2.Dense
