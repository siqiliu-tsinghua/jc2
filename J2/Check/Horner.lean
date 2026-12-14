module

public import J2.Check.PackedFrobenius
public import J2.Good.Root
public import Mathlib.Algebra.Field.ZMod

/-! # Sparse elimination with univariate targets and reduction of linear relations -/

@[expose] public section
noncomputable section
namespace J2.Check

open Good IsLocalRing
variable {K : Type*} [Field K] {σ : ℕ → K} {ps : List Sum} {q : Sum} {g : Groups} {a : ℤ}

def identity (ps : List Sum) (q : Sum) (a : ℤ) (g : Groups) :=
  a != 0 && (add (times (1,-a) q) (grouped ps g)).isEmpty

theorem Zeroes.identity [CharZero K] (h : Zeroes σ ps) (he : Check.identity ps q a g = true) :
    eval σ q = 0 := by
  rw [Check.identity,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at he
  have ht := congrArg (eval σ) he.2
  rw [eval_add,eval_times,h.grouped,value_one,mul_one,add_zero,eval,Int.cast_neg] at ht
  exact (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr he.1))

namespace Horner

def val {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a::l => a+x*val x l

def encode (m : ℕ) : List ℤ → Sum
  | [] => []
  | a::l => emit 1 a (times (m,1) (encode m l))

def monic (m t : ℕ) : List ℤ → Sum
  | [] => [(1,1)]
  | a::l => emit 1 a (times (m,t) (monic m t l))

def linear (m n : ℕ) (d r : List ℤ) := add (times (n,1) (encode m d)) (encode m r)

theorem encode_eval (σ : ℕ → K) (m : ℕ) (l : List ℤ) :
    eval σ (encode m l) = val (value σ m) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encode,eval_emit,eval_times,ih,Int.cast_one,one_mul,value_one,mul_one,val]

theorem monic_eval (σ : ℕ → K) (m t : ℕ) (l : List ℤ) :
    eval σ (monic m t l) = Packed.monicVal ((t:K)*value σ m) l := by
  induction l with
  | nil => simp [monic,eval,value_one,Packed.monicVal]
  | cons a l ih =>
    rw [monic,eval_emit,eval_times,ih,Int.cast_natCast,value_one,mul_one,Packed.monicVal]

theorem linear_eval (σ : ℕ → K) (m n : ℕ) (d r : List ℤ) :
    eval σ (linear m n d r) = val (value σ m) d * value σ n + val (value σ m) r := by
  rw [linear,eval_add,eval_times,encode_eval,encode_eval,Int.cast_one,one_mul,mul_comm]

theorem map_val {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (l : List ℤ) :
    φ (val x l) = val (φ x) l := by
  induction l with
  | nil => rw [val,map_zero,val]
  | cons a l ih => rw [val,map_add,map_intCast,map_mul,ih,val]

variable {A : ValuationSubring K} {x y : K} {r s p : ℕ}

theorem red {t : ResidueField A} (h : Red A x t) (l : List ℤ) : Red A (val x l) (val t l) := by
  induction l with
  | nil => exact Red.zero _
  | cons a l ih => exact (Red.int _ a).add (h.mul ih)

theorem solve [CharP (ResidueField A) p] (hp : Nat.Prime p) (hx : Red A x r)
    {d l : List ℤ} (he : val x d*y+val x l = 0)
    (hd : val (r:ZMod p) d ≠ 0) (hl : val (r:ZMod p) d*s+val (r:ZMod p) l = 0) :
    Red A y s := by
  let : _root_.Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_refl p) (ResidueField A)
  have hn := (map_ne_zero_iff φ φ.injective).mpr hd
  have hh := congrArg φ hl
  rw [map_add,map_mul,map_val,map_val,map_natCast,map_natCast,map_zero] at hh
  rw [map_val,map_natCast] at hn
  exact (red hx l).neg.solve (red hx d) hn (eq_neg_of_add_eq_zero_left he)
    (eq_neg_of_add_eq_zero_left hh)

end Horner

end J2.Check
