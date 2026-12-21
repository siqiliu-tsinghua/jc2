module

public import J2.ThreeNinetyOne.Eleven.SingleScale
public import J2.Check.Box

/-! # Truncated integer encodings of the reference polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box
namespace Wide

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

/-- The first three exponents have a checked upper bound. The last
exponent is unrestricted, but only the first `cut` digits are stored. -/
structure Layout where
  size : Size
  cut : ℕ

def radix : ℕ := 2^256

variable {L : Layout} {r s : Code}

def Layout.bank (L : Layout) := radix^L.cut

def key (i j k l : ℕ) := 3^i*2^j*11^k*5^l

def Layout.label (L : Layout) (i : ℕ) :=
  key (i%L.size.1) (i/L.size.1%L.size.2.1) (i/L.size.1/L.size.2.1%L.size.2.2)
    (i/L.size.1/L.size.2.1/L.size.2.2)

def atom (L : Layout) (i j k l m : ℕ) : Code :=
  ⟨m*radix^(Code.index L.size i j k l),m,(i,j,k)⟩

def times (L : Layout) (a b : Code) : Code :=
  ⟨a.value*b.value%L.bank,a.mass*b.mass,a.deg+b.deg⟩

def digit (r : Code) (i : ℕ) := r.value/radix^i % radix

def Encodes (L : Layout) (σ : ℕ → K) (r : Code) (a : K) : Prop :=
  Fits r.deg L.size → ∃ f : Polynomial ℕ,
    f.eval radix ≡ r.value [MOD L.bank] ∧ f.eval 1 = r.mass ∧
    Represents L.size (σ 3) (σ 2) (σ 11) (σ 5) r.deg f a

theorem eval_key (σ : ℕ → K) (i j k l : ℕ) :
    Check.value σ (key i j k l) = σ 3^i * σ 2^j * σ 11^k * σ 5^l := by
  simp only [key,Check.value_mul,Check.value_pow,
    Check.value_prime σ (by decide : Nat.Prime 3),Check.value_prime σ (by decide : Nat.Prime 2),
    Check.value_prime σ (by decide : Nat.Prime 11),Check.value_prime σ (by decide : Nat.Prime 5)]

theorem atom_ok (L : Layout) (σ : ℕ → K) (i j k l m : ℕ) :
    Encodes L σ (atom L i j k l m) (m*Check.value σ (key i j k l)) := by
  intro h
  have hi : i < L.size.1 := h.1
  have hj : j < L.size.2.1 := h.2.1
  have hk : k < L.size.2.2 := h.2.2
  have hv : Check.Box.digit L.size (Code.index L.size i j k l) = (i,j,k) ∧
      atIndex L.size (σ 3) (σ 2) (σ 11) (σ 5) (Code.index L.size i j k l) =
        Check.value σ (key i j k l) := by
    simp only [Check.Box.digit,Code.index,atIndex,eval_key,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hi),Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hk),Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,
      Nat.div_eq_of_lt hk,zero_add,and_self]
  refine ⟨monomial (Code.index L.size i j k l) m,?_,?_,?_⟩
  · simp [atom,← C_mul_X_pow_eq_monomial,Nat.ModEq]
  · simp [atom,← C_mul_X_pow_eq_monomial]
  · rw [← hv.2]
    exact .atom _ _ hv.1.le

theorem Encodes.add (h : Encodes L σ r a) (k : Encodes L σ s b) :
    Encodes L σ (Code.plus r s) (a+b) := by
  intro hd
  obtain ⟨f,hf,h₁,h₂⟩ := h (hd.mono (le_sup_left (a := r.deg) (b := s.deg)))
  obtain ⟨g,hg,k₁,k₂⟩ := k (hd.mono (le_sup_right (a := r.deg) (b := s.deg)))
  exact ⟨f+g,by rw [Polynomial.eval_add]; exact hf.add hg,
    by rw [Polynomial.eval_add,h₁,k₁];rfl,.plus (h₂.mono le_sup_left) (k₂.mono le_sup_right)⟩

theorem Encodes.mul (h : Encodes L σ r a) (k : Encodes L σ s b) :
    Encodes L σ (times L r s) (a*b) := by
  intro hd
  have h₃ : r.deg ≤ (times L r s).deg := ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have h₄ : s.deg ≤ (times L r s).deg := ⟨Nat.le_add_left ..,Nat.le_add_left ..,Nat.le_add_left ..⟩
  obtain ⟨f,hf,h₁,h₂⟩ := h (hd.mono h₃)
  obtain ⟨g,hg,k₁,k₂⟩ := k (hd.mono h₄)
  refine ⟨f*g,?_,by rw [Polynomial.eval_mul,h₁,k₁];rfl,h₂.mul k₂ hd⟩
  rw [Polynomial.eval_mul]
  exact (hf.mul hg).trans (Nat.mod_modEq _ _).symm

theorem coeff_digits (f : Polynomial ℕ) (hc : f.eval 1 < radix) (i : ℕ) :
    f.eval radix/radix^i % radix = f.coeff i := by
  induction i generalizing f with
  | zero =>
    obtain ⟨k,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hc
    have hk : k < radix := by omega
    rw [pow_zero,Nat.div_one,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,coeff_add,coeff_C_zero,
      mul_coeff_zero,coeff_X_zero,zero_mul,add_zero]
  | succ i ih =>
    obtain ⟨k,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hc
    have hk : k < radix := by omega
    rw [pow_succ',← Nat.div_div_eq_div_mul,Polynomial.eval_add,eval_C,Polynomial.eval_mul,
      eval_X,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hk,zero_add,
      ih g (by omega),coeff_add,coeff_C_of_ne_zero (by omega),zero_add,coeff_X_mul]

theorem read_digit {f : Polynomial ℕ} (hf : f.eval radix ≡ r.value [MOD L.bank])
    (hm : f.eval 1 < radix) (hi : i < L.cut) : digit r i = f.coeff i := by
  have hd := Nat.ModEq.of_dvd (pow_dvd_pow radix hi) hf
  change f.eval radix % radix^(i+1) = r.value % radix^(i+1) at hd
  rw [digit,← coeff_digits f hm i,← Nat.mod_mul_right_div_self,← pow_succ,← hd,
    pow_succ,Nat.mod_mul_right_div_self]

end Wide

end Single

end J2.ThreeNinetyOne.Eleven
