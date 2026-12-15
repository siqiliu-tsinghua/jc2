module

public import J2.Check.Lanes.Index

/-! # Packed bivariate coefficient cells for modular polynomial identities -/

@[expose] public section
namespace J2.Check.Lanes
open Polynomial Packed

structure Cell where
  code : ℕ
  mass : ℕ
  deg : ℕ

namespace Cell

def mono (i a : ℕ) : Cell := ⟨a*base^i,a,i%width⟩
def lit (a : ℕ) : Cell := ⟨a,a,0⟩
def fst : Cell := ⟨base,1,1⟩
def snd : Cell := ⟨base^width,1,0⟩
def plus (a b : Cell) : Cell := ⟨a.code+b.code,a.mass+b.mass,max a.deg b.deg⟩
def prod (a b : Cell) : Cell := ⟨a.code*b.code,a.mass*b.mass,a.deg+b.deg⟩
/-- With stride forty, the largest exponent in the second variable in the
degree-five certificates is 49. -/
def capacity : ℕ := 2048

def test (p : ℕ) (a : Cell) : Bool :=
  a.deg < width && a.mass < base && fast p capacity a.code

def row (radix : ℕ) : ℕ → ℕ → Cell
  | 0, w => lit w
  | n+1, w =>
      if w < radix then lit w else plus (lit (w%radix)) (prod fst (row radix n (w/radix)))

def readBase (radix : ℕ) : List ℕ → Cell
  | [] => lit 0
  | [i] => row radix 39 i
  | i::j::l => plus (row radix 39 i) (prod snd (readBase radix (j::l)))

abbrev read := readBase 64

variable {K : Type*} [Field K] {x y u v : K} {a b : Cell} {p : ℕ}

def Encodes (x y : K) (a : Cell) (u : K) : Prop :=
  a.deg < width → ∃ f : Polynomial ℕ, f.eval base = a.code ∧ f.eval 1 = a.mass ∧
    Represents x y a.deg f u

theorem mono_ok (x y : K) (i a : ℕ) : Encodes x y (mono i a) (a*atIndex x y i) := by
  intro _
  refine ⟨monomial i a,?_,?_,.atom _ _ le_rfl⟩ <;>
    simp [mono,← C_mul_X_pow_eq_monomial]

theorem lit_ok (x y : K) (a : ℕ) : Encodes x y (lit a) a := by
  have he : mono 0 a = lit a := by simp [mono,lit]
  simpa [he,atIndex] using mono_ok x y 0 a

theorem fst_ok (x y : K) : Encodes x y fst x := by
  have he : mono 1 1 = fst := by rfl
  simpa [he,atIndex,width] using mono_ok x y 1 1

theorem snd_ok (x y : K) : Encodes x y snd y := by
  have he : mono width 1 = snd := by rfl
  rw [← he]
  simpa [atIndex,width] using mono_ok x y width 1

theorem Encodes.add (h : Encodes x y a u) (g : Encodes x y b v) :
    Encodes x y (plus a b) (u+v) := by
  intro he
  change max a.deg b.deg < width at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h (by omega)
  obtain ⟨l,h₄,h₅,h₆⟩ := g (by omega)
  refine ⟨f+l,?_,?_,.plus (h₃.mono (le_max_left ..)) (h₆.mono (le_max_right ..))⟩
  · rw [Polynomial.eval_add,h₁,h₄]; rfl
  rw [Polynomial.eval_add,h₂,h₅]; rfl

theorem Encodes.mul (h : Encodes x y a u) (g : Encodes x y b v) :
    Encodes x y (prod a b) (u*v) := by
  intro he
  change a.deg+b.deg < width at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h (by omega)
  obtain ⟨l,h₄,h₅,h₆⟩ := g (by omega)
  refine ⟨f*l,?_,?_,h₃.mul h₆ he⟩
  · rw [Polynomial.eval_mul,h₁,h₄]; rfl
  rw [Polynomial.eval_mul,h₂,h₅]; rfl

theorem Encodes.zero_byte [CharP K p] (h : Encodes x y a u) (hp : p ≤ 256)
    (he : test p a = true) : u = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h he.1.1
  have hz := h₃.value_eq
  rw [zero_map (p := p) (by rw [h₂]; exact he.1.2)
    (by rw [h₁]; exact fast_byte hp he.2 : divisible p capacity _ = true),sum_zero_index] at hz
  exact hz.symm

theorem Encodes.zero [CharP K p] (h : Encodes x y a u) (hp : p ≤ 64)
    (he : test p a = true) : u = 0 :=
  h.zero_byte (by omega) he

theorem row_ok (x y : K) (radix n w : ℕ) : ∃ v, Encodes x y (row radix n w) v := by
  induction n generalizing w with
  | zero => exact ⟨_,lit_ok x y _⟩
  | succ n ih =>
    rw [row]
    split
    · exact ⟨_,lit_ok x y _⟩
    obtain ⟨v,hv⟩ := ih (w/radix)
    exact ⟨_,(lit_ok x y _).add ((fst_ok x y).mul hv)⟩

theorem read_base_ok (x y : K) (radix : ℕ) (l : List ℕ) : ∃ v, Encodes x y (readBase radix l) v := by
  induction l with
  | nil => exact ⟨_,lit_ok x y _⟩
  | cons i l ih =>
    cases l with
    | nil => exact row_ok x y radix 39 i
    | cons j l =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := row_ok x y radix 39 i
      exact ⟨_,hu.add ((snd_ok x y).mul hv)⟩

theorem read_ok (x y : K) (l : List ℕ) : ∃ v, Encodes x y (read l) v :=
  read_base_ok x y 64 l

end Cell

end J2.Check.Lanes
