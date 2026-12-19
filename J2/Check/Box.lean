module

public import J2.Check.Lanes.Mask

/-! # Mixed-radix checks over small prime fields

Flatten four exponents to a single natural number. The box bounds the first
three coordinates of all products. The sum of the coefficients bounds every
digit of the resulting univariate polynomial at the packed base. -/

@[expose] public section
namespace J2.Check.Box
open Polynomial Packed

abbrev Size := ℕ × ℕ × ℕ

def Fits (d s : Size) := d.1 < s.1 ∧ d.2.1 < s.2.1 ∧ d.2.2 < s.2.2
instance (d s : Size) : Decidable (Fits d s) := by unfold Fits; infer_instance

variable {K : Type*} [Field K] {x y z t u v : K} {s d e : Size}
    {i j k n p : ℕ} {f g : Polynomial ℕ}

theorem Fits.mono (h : Fits e s) (he : d ≤ e) : Fits d s :=
  ⟨lt_of_le_of_lt he.1 h.1,lt_of_le_of_lt he.2.1 h.2.1,lt_of_le_of_lt he.2.2 h.2.2⟩

def digit (s : Size) (i : ℕ) : Size :=
  (i%s.1,i/s.1%s.2.1,i/s.1/s.2.1%s.2.2)

def atIndex (s : Size) (x y z t : K) (i : ℕ) :=
  x^(i%s.1)*y^(i/s.1%s.2.1)*z^(i/s.1/s.2.1%s.2.2)*t^(i/s.1/s.2.1/s.2.2)

theorem add_digit (h : i%n+j%n < n) :
    (i+j)%n = i%n+j%n ∧ (i+j)/n = i/n+j/n := by
  refine ⟨(Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h),?_⟩
  have hh : i+j = (i%n+j%n)+n*(i/n+j/n) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [hh,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem atIndex_add (hi : digit s i ≤ d) (hj : digit s j ≤ e) (he : Fits (d+e) s) :
    digit s (i+j) ≤ d+e ∧
    atIndex s x y z t (i+j) = atIndex s x y z t i*atIndex s x y z t j := by
  have h₁ : i%s.1+j%s.1 ≤ d.1+e.1 := Nat.add_le_add hi.1 hj.1
  have h₂ : i/s.1%s.2.1+j/s.1%s.2.1 ≤ d.2.1+e.2.1 := Nat.add_le_add hi.2.1 hj.2.1
  have h₃ : i/s.1/s.2.1%s.2.2+j/s.1/s.2.1%s.2.2 ≤ d.2.2+e.2.2 := Nat.add_le_add hi.2.2 hj.2.2
  obtain ⟨ha,hb⟩ := add_digit (h₁.trans_lt he.1)
  obtain ⟨hc,hd⟩ := add_digit (h₂.trans_lt he.2.1)
  obtain ⟨hf,hg⟩ := add_digit (h₃.trans_lt he.2.2)
  refine ⟨by rw [digit,ha,hb,hc,hd,hf]; exact ⟨h₁,h₂,h₃⟩,?_⟩
  rw [atIndex,atIndex,atIndex,ha,hb,hc,hd,hf,hg,pow_add,pow_add,pow_add,pow_add]
  ring

inductive Represents (s : Size) (x y z t : K) (d : Size) : Polynomial ℕ → K → Prop
  | atom (i a : ℕ) (h : digit s i ≤ d) :
      Represents s x y z t d (monomial i a) (a*atIndex s x y z t i)
  | plus {f g : Polynomial ℕ} {u v : K} : Represents s x y z t d f u → Represents s x y z t d g v →
      Represents s x y z t d (f+g) (u+v)

namespace Represents

theorem mono (h : Represents s x y z t d f u) (he : d ≤ e) : Represents s x y z t e f u := by
  induction h with
  | atom i a hi => exact .atom _ _ (hi.trans he)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem left (h : Represents s x y z t e g v) (hi : digit s i ≤ d) (he : Fits (d+e) s) (a : ℕ) :
    Represents s x y z t (d+e) (monomial i a*g) (a*atIndex s x y z t i*v) := by
  induction h with
  | atom j b hj =>
    obtain ⟨h₁,h₂⟩ := atIndex_add (x := x) (y := y) (z := z) (t := t) hi hj he
    rw [monomial_mul_monomial,mul_mul_mul_comm,← h₂,← Nat.cast_mul]
    exact .atom _ _ h₁
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem mul (h : Represents s x y z t d f u) (hg : Represents s x y z t e g v) (he : Fits (d+e) s) :
    Represents s x y z t (d+e) (f*g) (u*v) := by
  induction h with
  | atom i a hi => exact hg.left hi he a
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

theorem value_eq (h : Represents s x y z t d f u) :
    (f.map (Nat.castRingHom K)).sum (fun i a => a*atIndex s x y z t i) = u := by
  induction h with
  | atom i a hi =>
    rw [map_monomial,sum_monomial_index _ _ (by simp)]
    rfl
  | plus _ _ h₁ h₂ =>
    rw [Polynomial.map_add,sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),h₁,h₂]

end Represents

theorem map_zero [CharP K p] (f : Polynomial ℕ) {n : ℕ}
    (h : f.eval 1 < base) (hd : divisible p n (f.eval base) = true) :
    f.map (Nat.castRingHom K) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [divisible,beq_iff_eq] at hd
    rw [base_zero f hd,Polynomial.map_zero]
  | succ n ih =>
    rw [divisible,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,beq_iff_eq] at hd
    rcases hd with hd|⟨hr,hd⟩
    · rw [base_zero f hd,Polynomial.map_zero]
    obtain ⟨i,g,rfl⟩ := split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    have hi : i < base := by omega
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi] at hr
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hi,zero_add] at hd
    have hv : (i:K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero hr)
    rw [Polynomial.map_add,map_C,Polynomial.map_mul,ih g (by omega) hd,mul_zero,add_zero]
    simp [hv]

structure Code where
  value : ℕ
  mass : ℕ
  deg : Size

namespace Code

def index (s : Size) (i j k l : ℕ) := i+s.1*(j+s.2.1*(k+s.2.2*l))

def atom (s : Size) (i j k l a : ℕ) : Code := ⟨a*base^(index s i j k l),a,(i,j,k)⟩
def plus (a b : Code) : Code := ⟨a.value+b.value,a.mass+b.mass,a.deg ⊔ b.deg⟩
def prod (a b : Code) : Code := ⟨a.value*b.value,a.mass*b.mass,a.deg+b.deg⟩

def test (s : Size) (p n : ℕ) (a : Code) : Bool :=
  decide (Fits a.deg s) && a.mass < base && Lanes.fast p n a.value

variable {a b : Code}

def Encodes (s : Size) (x y z t : K) (a : Code) (u : K) : Prop :=
  Fits a.deg s → ∃ f : Polynomial ℕ,
    f.eval base = a.value ∧ f.eval 1 = a.mass ∧ Represents s x y z t a.deg f u

theorem atom_ok (s : Size) (x y z t : K) (i j k l a : ℕ) :
    Encodes s x y z t (atom s i j k l a) (a*(x^i*y^j*z^k*t^l)) := by
  intro h
  have hi : i < s.1 := h.1
  have hj : j < s.2.1 := h.2.1
  have hk : k < s.2.2 := h.2.2
  have hv : digit s (index s i j k l) = (i,j,k) ∧
      atIndex s x y z t (index s i j k l) = x^i*y^j*z^k*t^l := by
    simp only [digit,index,atIndex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hk),
      Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hk,zero_add,and_self]
  refine ⟨monomial (index s i j k l) a,?_,?_,?_⟩
  · simp [atom,← C_mul_X_pow_eq_monomial]
  · simp [atom,← C_mul_X_pow_eq_monomial]
  · rw [← hv.2]
    exact .atom _ _ hv.1.le

theorem Encodes.add (h : Encodes s x y z t a u) (k : Encodes s x y z t b v) :
    Encodes s x y z t (plus a b) (u+v) := by
  intro hd
  obtain ⟨f,hf,h₁,h₂⟩ := h (hd.mono (le_sup_left (a := a.deg) (b := b.deg)))
  obtain ⟨g,hg,k₁,k₂⟩ := k (hd.mono (le_sup_right (a := a.deg) (b := b.deg)))
  exact ⟨f+g,by rw [Polynomial.eval_add,hf,hg];rfl,
    by rw [Polynomial.eval_add,h₁,k₁];rfl,.plus (h₂.mono le_sup_left) (k₂.mono le_sup_right)⟩

theorem Encodes.mul (h : Encodes s x y z t a u) (k : Encodes s x y z t b v) :
    Encodes s x y z t (prod a b) (u*v) := by
  intro hd
  have h₃ : a.deg ≤ (prod a b).deg := ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have h₄ : b.deg ≤ (prod a b).deg := ⟨Nat.le_add_left ..,Nat.le_add_left ..,Nat.le_add_left ..⟩
  obtain ⟨f,hf,h₁,h₂⟩ := h (hd.mono h₃)
  obtain ⟨g,hg,k₁,k₂⟩ := k (hd.mono h₄)
  exact ⟨f*g,by rw [Polynomial.eval_mul,hf,hg];rfl,
    by rw [Polynomial.eval_mul,h₁,k₁];rfl,h₂.mul k₂ hd⟩

theorem Encodes.zero [CharP K p] (h : Encodes s x y z t a u) (hp : p ≤ 256)
    (he : test s p n a = true) : u = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨f,hf,h₁,h₂⟩ := h he.1.1
  have hh := h₂.value_eq
  rw [Box.map_zero f (h₁.trans_lt he.1.2) (hf.symm ▸ Lanes.fast_byte hp he.2)] at hh
  simpa using hh.symm

end Code

end J2.Check.Box
