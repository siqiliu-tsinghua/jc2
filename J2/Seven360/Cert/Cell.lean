module

public import J2.Seven360.Cert.Index

/-! # A bounded packed polynomial in four field elements -/

@[expose] public section
namespace J2.Seven360.Cert
open Polynomial Check.Packed

structure Cell where
  code : ℕ
  mass : ℕ
  deg : ℕ

namespace Cell

def mono (i a : ℕ) : Cell := ⟨a*base^i,a,weight i⟩
def lit (a : ℕ) : Cell := ⟨a,a,0⟩
def plus (a b : Cell) : Cell := ⟨a.code+b.code,a.mass+b.mass,max a.deg b.deg⟩
def prod (a b : Cell) : Cell := ⟨a.code*b.code,a.mass*b.mass,a.deg+b.deg⟩

def test (a : Cell) :=
  a.deg ≤ 23 && a.mass < base && Check.Lanes.fast 17 27648 a.code

variable {K : Type*} [Field K] {x t z y u v : K} {a b : Cell}

def Encodes (x t z y : K) (a : Cell) (u : K) : Prop :=
  a.deg ≤ 23 → ∃ f : Polynomial ℕ, f.eval base = a.code ∧ f.eval 1 ≤ a.mass ∧
    Represents x t z y a.deg f u

theorem mono_ok (x t z y : K) (i a : ℕ) :
    Encodes x t z y (mono i a) (a*atIndex x t z y i) := by
  intro _
  refine ⟨monomial i a,?_,?_,.atom _ _ le_rfl⟩ <;>
    simp [mono,← C_mul_X_pow_eq_monomial]

theorem lit_ok (x t z y : K) (a : ℕ) : Encodes x t z y (lit a) a := by
  have he : mono 0 a = lit a := by simp [mono,lit,weight]
  simpa [he,atIndex] using mono_ok x t z y 0 a

theorem zero_ok (x t z y : K) : Encodes x t z y (lit 0) 0 := by
  simpa using lit_ok x t z y 0

theorem Encodes.add (h : Encodes x t z y a u) (g : Encodes x t z y b v) :
    Encodes x t z y (plus a b) (u+v) := by
  intro he
  change max a.deg b.deg ≤ 23 at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h (by omega)
  obtain ⟨l,h₄,h₅,h₆⟩ := g (by omega)
  refine ⟨f+l,?_,?_,.plus (h₃.mono (le_max_left ..)) (h₆.mono (le_max_right ..))⟩
  · rw [Polynomial.eval_add,h₁,h₄]; rfl
  rw [Polynomial.eval_add]; exact Nat.add_le_add h₂ h₅

theorem Encodes.mul (h : Encodes x t z y a u) (g : Encodes x t z y b v) :
    Encodes x t z y (prod a b) (u*v) := by
  intro he
  change a.deg+b.deg ≤ 23 at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h (by omega)
  obtain ⟨l,h₄,h₅,h₆⟩ := g (by omega)
  refine ⟨f*l,?_,?_,h₃.mul h₆ he⟩
  · rw [Polynomial.eval_mul,h₁,h₄]; rfl
  rw [Polynomial.eval_mul]; exact Nat.mul_le_mul h₂ h₅


theorem Encodes.zero [CharP K 17] (h : Encodes x t z y a u)
    (he : test a = true) : u = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨f,h₁,h₂,h₃⟩ := h he.1.1
  have hz := h₃.value_eq
  rw [Check.Lanes.zero_map (p := 17) (h₂.trans_lt he.1.2)
    (by rw [h₁]; exact Check.Lanes.fast_byte (by decide) he.2 :
      divisible 17 27648 _ = true),sum_zero_index] at hz
  exact hz.symm

end Cell

namespace Cell

/-- Digits of a literal run over all monomials up to its indicated weight.
Zero tails can stop before the end of any of the four ranges. -/
abbrev Reader := ℕ → ℕ → Cell × ℕ

def scan (read : Reader) (stride step : ℕ) : ℕ → Reader
  | 0 => read
  | n+1 => fun d r =>
    if r == 0 then (lit 0,0) else
      let p := read d r
      if p.2 == 0 || d < step then p else
        let q := scan read stride step n (d-step) p.2
        (plus p.1 (prod (mono stride 1) q.1),q.2)


open Check.Lanes

def band (d : ℕ) : ℕ := stripe (d+1)*31

theorem band_succ (d : ℕ) : band (d+1) = 31+base*band d := by
  have he : base^(d+1+1) = (1+base*stripe (d+1))*(base-1)+1 := by
    rw [pow_succ',← stripe_equation (d+1),add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [band,band,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem band_ok {K : Type*} [Field K] (x t z y : K) (d w : ℕ) (he : w &&& band d = w) :
    ∃ a, Encodes x t z y ⟨w,31*(d+1),d⟩ a := by
  induction d generalizing w with
  | zero =>
    have hw : w ≤ 31 := he ▸ (show w &&& band 0 ≤ 31 from Nat.and_le_right)
    refine ⟨(w : K),?_⟩
    intro _
    obtain ⟨f,h₁,h₂,h₃⟩ := lit_ok x t z y w (by simp [lit])
    exact ⟨f,h₁,h₂.trans hw,h₃⟩
  | succ n ih =>
    have hs : w % base ≤ 31 := by
      have hh := congrArg (· % base) he
      rw [show (w &&& band (n+1)) % base = (w%base &&& (band (n+1)%base)) from
        Nat.and_mod_two_pow (n := 64),band_succ,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 31 < base)] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : w / base &&& band n = w / base := by
      have hh := congrArg (· >>> 64) he
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^64 from rfl,band_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 31 < base),zero_add] at hh
      exact hh
    obtain ⟨a,ha⟩ := ih (w/base) ht
    have h := (lit_ok x t z y (w%base)).add ((mono_ok x t z y 1 1).mul ha)
    refine ⟨(w%base : ℕ)+1*atIndex x t z y 1*a,?_⟩
    intro hn
    change n+1 ≤ 23 at hn
    have heq : max 0 (weight 1+n) = n+1 := by
      rw [show weight 1 = 1 by decide]; omega
    obtain ⟨f,h₁,h₂,h₃⟩ := h (heq.le.trans hn)
    simp only [plus,prod,lit,mono,pow_one,one_mul,Nat.mod_add_div,heq] at h₁ h₂ h₃
    exact ⟨f,h₁,by change _ ≤ 31*(n+1+1); omega,by simpa using h₃⟩

/-- Spread three groups of at most eleven five-bit digits using a geometric sum. -/
def scatter (a : ℕ) := a * ((2^(59*11)-1)/(2^59-1)) &&& band 10

def xRun : Reader := fun d w =>
  let r := w % 32^(d+1)
  let u := (scatter (r%32^11) + base^11*scatter (r/32^11%32^11) +
    base^22*scatter (r/32^22)) &&& band d
  (⟨u,31*(d+1),d⟩,w/32^(d+1))

def tRun := scan xRun 24 2 11
def zRun := scan tRun 288 3 7
def yRun := scan zRun 2304 2 11
def read (n : ℕ) := (yRun (n%32) (n/32)).1

variable {K : Type*} [Field K] {x t z y : K}

def Safe (x t z y : K) (r : Reader) := ∀ d w, ∃ a, Encodes x t z y (r d w).1 a

theorem Safe.scan {r : Reader} (h : Safe x t z y r) (stride step n : ℕ) :
    Safe x t z y (Cell.scan r stride step n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro d w
    simp only [Cell.scan]
    split
    · exact ⟨_,zero_ok x t z y⟩
    split
    · exact h _ _
    obtain ⟨a,ha⟩ := h d w
    obtain ⟨b,hb⟩ := ih (d-step) (r d w).2
    exact ⟨_,ha.add ((mono_ok x t z y stride 1).mul hb)⟩

theorem read_ok (x t z y : K) (n : ℕ) : ∃ a, Encodes x t z y (read n) a := by
  have h : Safe x t z y xRun := by
    intro d w
    apply band_ok x t z y d
    simp [Nat.and_assoc]
  exact (((h.scan 24 2 11).scan 288 3 7).scan 2304 2 11) _ _

end Cell

end J2.Seven360.Cert
