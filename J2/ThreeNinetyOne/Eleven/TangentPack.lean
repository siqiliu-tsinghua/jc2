module

public import J2.Check.Packed
public import J2.Check.LinearMod
public import J2.ThreeNinetyOne.Eleven.Direction

/-! # Packing linear forms in the residue coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Packed

def axis (i : ℕ) : Word := (base^i,1)

def scaleWord (r : ℤ) (v : Word) := prod (lit (r%7).toNat) v

def digit (v : Word) (i : ℕ) := v.1/base^i % base

def Packs (n : ℕ) (x : ℕ → K) (v : Word) (a : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval base = v.1 ∧ f.eval 1 = v.2 ∧
    (∑ j ∈ Finset.range n, (f.coeff j:K)*x j) = a

theorem coeff_digits (f : Polynomial ℕ) (hc : f.eval 1 < base) (i : ℕ) :
    f.eval base/base^i % base = f.coeff i := by
  induction i generalizing f with
  | zero =>
    obtain ⟨k,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hc
    have hk : k < base := by omega
    rw [pow_zero,Nat.div_one,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,coeff_add,coeff_C_zero,
      mul_coeff_zero,coeff_X_zero,zero_mul,add_zero]
  | succ i ih =>
    obtain ⟨k,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hc
    have hk : k < base := by omega
    rw [pow_succ',← Nat.div_div_eq_div_mul,Polynomial.eval_add,eval_C,Polynomial.eval_mul,
      eval_X,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hk,zero_add,
      ih g (by omega),coeff_add,coeff_C_of_ne_zero (by omega),zero_add,coeff_X_mul]

variable {x : ℕ → K} {s y : Word}

theorem Packs.axis (x : ℕ → K) (hi : i < n) : Packs n x (axis i) (x i) := by
  refine ⟨X^i,by simp [Tangent.axis],by simp [Tangent.axis],?_⟩
  simp [coeff_X_pow,hi]

theorem Packs.zero (n : ℕ) (x : ℕ → K) : Packs n x (lit 0) 0 :=
  ⟨0,eval_zero,eval_zero,by simp⟩

theorem Packs.add (hu : Packs n x s a) (hv : Packs n x y b) :
    Packs n x (Check.Packed.plus s y) (a+b) := by
  obtain ⟨f,hf,hf',rfl⟩ := hu
  obtain ⟨g,hg,hg',rfl⟩ := hv
  refine ⟨f+g,by rw [Polynomial.eval_add,hf,hg]; rfl,
    by rw [Polynomial.eval_add,hf',hg']; rfl,?_⟩
  simp only [coeff_add,Nat.cast_add,add_mul,Finset.sum_add_distrib]

theorem Packs.scale [CharP K 7] (hu : Packs n x s a) (r : ℤ) :
    Packs n x (scaleWord r s) ((r:K)*a) := by
  obtain ⟨f,hf,hf',rfl⟩ := hu
  let l := (r%7).toNat
  have he : (l:K) = (r:K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (7:ℤ) ≠ 0)),
      Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    have h₇ : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
    rw [h₇,zero_mul,sub_zero]
  refine ⟨C l*f,by rw [Polynomial.eval_mul,eval_C,hf]; rfl,
    by rw [Polynomial.eval_mul,eval_C,hf']; rfl,?_⟩
  simp only [coeff_C_mul,Nat.cast_mul,he,mul_assoc,Finset.mul_sum]

theorem Packs.read (hu : Packs n x s a) (hc : s.2 < base) :
    (∑ j ∈ Finset.range n, (digit s j:K)*x j) = a := by
  obtain ⟨f,hf,hf',rfl⟩ := hu
  rw [← hf'] at hc
  simp only [digit,← hf,coeff_digits f hc]

end Tangent

end J2.ThreeNinetyOne.Eleven
