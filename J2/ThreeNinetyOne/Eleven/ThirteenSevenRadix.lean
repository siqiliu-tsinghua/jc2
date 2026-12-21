module

public import J2.ThreeNinetyOne.Eleven.SingleLayer

/-! # Smaller digits for the seven-variable expansion -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box Check.Packed Tangent
namespace Narrow

/-- The seven-coordinate calculation needs many more slots. A digit of
112 bits suffices since every comparison checks its own mass bound. -/
structure Layout where
  size : Size
  cut : ℕ

def radix : ℕ := 2^112

def Layout.bank (L : Layout) := radix^L.cut

variable {L : Layout} {r : Code}

def atom (L : Layout) (i j k l m : ℕ) : Code :=
  ⟨m*radix^(Code.index L.size i j k l),m,(i,j,k)⟩

def times (L : Layout) (a b : Code) : Code :=
  ⟨a.value*b.value%L.bank,a.mass*b.mass,a.deg+b.deg⟩

def digit (r : Code) (i : ℕ) := r.value/radix^i % radix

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

structure Layer (L : Layout) where
  c : ℤ
  ref : Code
  lin : Word

def Layer.num (i : ℕ) : Layer L := ⟨i,atom L 0 0 0 0 i,lit 0⟩

def Layer.add (r s : Layer L) : Layer L :=
  ⟨r.c+s.c,Code.plus r.ref s.ref,Check.Packed.plus r.lin s.lin⟩

/-- Negation is performed with the positive multiplier 48. The
difference is a multiple of 49, zero even after division by the scale. -/
def Layer.neg (r : Layer L) : Layer L :=
  ⟨-r.c,times L (atom L 0 0 0 0 48) r.ref,scaleWord (-1) r.lin⟩

def Layer.prod (r s : Layer L) : Layer L :=
  ⟨r.c*s.c,times L r.ref s.ref,Check.Packed.plus (scaleWord r.c s.lin) (scaleWord s.c r.lin)⟩

instance : Add (Layer L) := ⟨Layer.add⟩
instance : Sub (Layer L) := ⟨fun a b => a.add b.neg⟩
instance : Mul (Layer L) := ⟨Layer.prod⟩
instance : NatCast (Layer L) := ⟨Layer.num⟩

end Narrow

end Thirteen

end J2.ThreeNinetyOne.Eleven
