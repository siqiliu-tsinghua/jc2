module

public import J2.Check.Packed

/-! # Exact polynomial identities in three variables by integer evaluation

An index stores the exponents in mixed radix. The first two are bounded by
the width, and the third has no degree bound. A separate bound on the sum
of the absolute coefficients ensures that equality of two integer codes
implies equality of the corresponding polynomials over any field. -/

@[expose] public section
namespace J2.Check.Exact
open Polynomial

variable {K : Type*} [Field K] {x y z u v : K} {d e i j n : ℕ} {f g : Polynomial ℕ}

def base : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096
def width : ℕ := 12

theorem base_zero (f : Polynomial ℕ) (h : f.eval base = 0) : f = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add,Nat.add_eq_zero_iff] at h
    rw [hf h.1,hg h.2,zero_add]
  | monomial n i =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.eval_mul,eval_C,eval_pow,eval_X] at h
    have := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by decide : base ≠ 0))
    simp [this]


theorem eq_of_code (hf : f.eval 1 < base) (hg : g.eval 1 < base)
    (he : f.eval base = g.eval base) : f = g := by
  generalize hn : f.eval base = n at *
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    by_cases h : n = 0
    · rw [h] at hn he
      rw [base_zero _ hn,base_zero _ he.symm]
    obtain ⟨i,p,rfl⟩ := Packed.split f
    obtain ⟨j,q,rfl⟩ := Packed.split g
    simp only [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hf hg hn he
    have ht := congrArg (· % base) (hn.trans he)
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show i < base by omega),Nat.mod_eq_of_lt (show j < base by omega)] at ht
    subst j
    have hp := Nat.eq_of_mul_eq_mul_left (by decide : 0 < base) (Nat.add_left_cancel (hn.trans he))
    have hl : p.eval base < n := by
      by_cases hz : p.eval base = 0
      · omega
      have := Nat.mul_lt_mul_of_pos_right (by decide : 1 < base) (Nat.pos_of_ne_zero hz)
      omega
    rw [ih _ hl (by omega : p.eval 1 < base) (by omega : q.eval 1 < base) rfl hp]

def digit (i : ℕ) := max (i%width) (i/width%width)
def atIndex (x y z : K) (i : ℕ) := x^(i%width)*y^(i/width%width)*z^(i/width/width)

theorem add_digit (hi : i%width ≤ d) (hj : j%width ≤ e) (he : d+e < width) :
    (i+j)%width = i%width+j%width ∧ (i+j)/width = i/width+j/width := by
  have h : i%width+j%width < width := by omega
  refine ⟨(Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h),?_⟩
  have hh : i+j = (i%width+j%width)+width*(i/width+j/width) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [hh,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]

theorem atIndex_add (hi : digit i ≤ d) (hj : digit j ≤ e) (he : d+e < width) :
    digit (i+j) ≤ d+e ∧ atIndex x y z (i+j) = atIndex x y z i*atIndex x y z j := by
  simp only [digit,max_le_iff] at hi hj ⊢
  obtain ⟨ha,hb⟩ := add_digit hi.1 hj.1 he
  obtain ⟨hc,hd⟩ := add_digit hi.2 hj.2 he
  refine ⟨by rw [ha,hb,hc];omega,?_⟩
  rw [atIndex,atIndex,atIndex,ha,hb,hc,hd,pow_add,pow_add,pow_add]
  ring

inductive Represents (x y z : K) (d : ℕ) : Polynomial ℕ → K → Prop
  | atom (i a : ℕ) (h : digit i ≤ d) :
      Represents x y z d (monomial i a) (a*atIndex x y z i)
  | plus {f g : Polynomial ℕ} {u v : K} : Represents x y z d f u → Represents x y z d g v →
      Represents x y z d (f+g) (u+v)

namespace Represents

theorem mono (h : Represents x y z d f u) (he : d ≤ e) : Represents x y z e f u := by
  induction h with
  | atom i a hi => exact .atom _ _ (hi.trans he)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem left (h : Represents x y z e g v) (hi : digit i ≤ d) (he : d+e < width) (a : ℕ) :
    Represents x y z (d+e) (monomial i a*g) (a*atIndex x y z i*v) := by
  induction h with
  | atom j b hj =>
    obtain ⟨h₁,h₂⟩ := atIndex_add (x := x) (y := y) (z := z) hi hj he
    rw [monomial_mul_monomial,mul_mul_mul_comm,← h₂,← Nat.cast_mul]
    exact .atom _ _ h₁
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem mul (h : Represents x y z d f u) (hg : Represents x y z e g v) (he : d+e < width) :
    Represents x y z (d+e) (f*g) (u*v) := by
  induction h with
  | atom i a hi => exact hg.left hi he a
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

theorem value_eq (h : Represents x y z d f u) :
    (f.map (Nat.castRingHom K)).sum (fun i a => a*atIndex x y z i) = u := by
  induction h with
  | atom i a hi =>
    rw [map_monomial,sum_monomial_index _ _ (by simp)]
    rfl
  | plus _ _ h₁ h₂ =>
    rw [Polynomial.map_add,sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),h₁,h₂]

end Represents

structure Code where
  value : ℤ
  mass : ℕ
  deg : ℕ

namespace Code

def atom (i a : ℕ) : Code := ⟨↑(a*base^i),a,digit i⟩
def neg (a : Code) : Code := ⟨-a.value,a.mass,a.deg⟩
def plus (a b : Code) : Code := ⟨a.value+b.value,a.mass+b.mass,max a.deg b.deg⟩
def prod (a b : Code) : Code := ⟨a.value*b.value,a.mass*b.mass,a.deg+b.deg⟩
def test (a : Code) : Bool := a.deg < width && a.mass < base && a.value == 0

variable {a b : Code}

def Encodes (x y z : K) (a : Code) (u : K) : Prop :=
  a.deg < width → ∃ (f g : Polynomial ℕ) (r s : K),
    (↑(f.eval base) : ℤ)-↑(g.eval base) = a.value ∧ f.eval 1+g.eval 1 = a.mass ∧
    Represents x y z a.deg f r ∧ Represents x y z a.deg g s ∧ r-s = u

theorem atom_ok (x y z : K) (i a : ℕ) :
    Encodes x y z (atom i a) (a*atIndex x y z i) := by
  intro _
  refine ⟨monomial i a,monomial i 0,_,_,?_,?_,.atom _ _ le_rfl,.atom _ _ le_rfl,?_⟩ <;>
    simp [atom,← C_mul_X_pow_eq_monomial]

theorem Encodes.negate (h : Encodes x y z a u) : Encodes x y z a.neg (-u) := by
  intro hd
  obtain ⟨f,g,r,s,hv,hm,hf,hg,rfl⟩ := h hd
  exact ⟨g,f,s,r,by rw [neg,← hv];simp,by rw [add_comm,hm];rfl,hg,hf,by ring⟩

theorem Encodes.add (h : Encodes x y z a u) (k : Encodes x y z b v) :
    Encodes x y z (plus a b) (u+v) := by
  intro hd
  rw [plus] at hd
  obtain ⟨f,g,r,s,hv,hm,hf,hg,rfl⟩ := h (lt_of_le_of_lt (le_max_left ..) hd)
  obtain ⟨p,q,t,w,hv',hm',hp,hq,rfl⟩ := k (lt_of_le_of_lt (le_max_right ..) hd)
  refine ⟨f+p,g+q,r+t,s+w,?_,?_,
    .plus (hf.mono (le_max_left ..)) (hp.mono (le_max_right ..)),
    .plus (hg.mono (le_max_left ..)) (hq.mono (le_max_right ..)),by ring⟩
  · simp only [Polynomial.eval_add,plus,← hv,← hv',Nat.cast_add];ring
  simp only [Polynomial.eval_add,plus,← hm,← hm'];ring

theorem Encodes.mul (h : Encodes x y z a u) (k : Encodes x y z b v) :
    Encodes x y z (prod a b) (u*v) := by
  intro hd
  change a.deg+b.deg < width at hd
  obtain ⟨f,g,r,s,hv,hm,hf,hg,rfl⟩ := h (by omega)
  obtain ⟨p,q,t,w,hv',hm',hp,hq,rfl⟩ := k (by omega)
  refine ⟨f*p+g*q,f*q+g*p,r*t+s*w,r*w+s*t,?_,?_,
    .plus (hf.mul hp hd) (hg.mul hq hd),.plus (hf.mul hq hd) (hg.mul hp hd),by ring⟩
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,prod,← hv,← hv',Nat.cast_add,Nat.cast_mul];ring
  simp only [Polynomial.eval_add,Polynomial.eval_mul,prod,← hm,← hm'];ring

theorem Encodes.zero (h : Encodes x y z a u) (ht : a.test = true) : u = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  obtain ⟨f,g,r,s,hv,hm,hf,hg,rfl⟩ := h ht.1.1
  have he : f = g := eq_of_code (by omega) (by omega) (by omega)
  rw [← hf.value_eq,← hg.value_eq,he,sub_self]

end Code
end J2.Check.Exact
