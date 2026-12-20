module

public import J2.Check.Lanes.Quotient
public import J2.Check.Horner

/-! # 将一元参数及其幂的多项式装入商中 -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes.Quotient
open Packed

variable {K : Type*} [Field K] {x a b : K} {c : Plan} {u v : Elem c}

def residue (i : ℤ) := (i%29).toNat
def pack (d t : ℕ) : List ℤ → ℕ
  | [] => t
  | i::l => residue i + base^d * pack d t l

def Plan.ofList (l r : List ℤ) (d : ℕ) : Plan :=
  ⟨d*l.length,pack d 1 l,base^(d-1)*pack d 0 r⟩

def Elem.series (c : Plan) (d : ℕ) (l : List ℤ) : Elem c :=
  ⟨pack d 0 l,decide (l.length ≤ 8192)⟩

def Elem.int (c : Plan) (i : ℤ) : Elem c := ⟨residue i,true⟩

def Elem.eval (u : Elem c) : List ℤ → Elem c
  | [] => 0
  | i::l => Elem.int c i + u * u.eval l

def Elem.monic (u : Elem c) : List ℤ → Elem c
  | [] => 1
  | i::l => Elem.int c i + u * u.monic l

def Elem.derived (u : Elem c) : List ℤ → Elem c
  | [] => 0
  | _::l => u.monic l + u * u.derived l

theorem power_word (x : K) (d : ℕ) : Encodes x (base^d,1) (x^d) := by
  induction d with
  | zero => simpa [lit] using constant x 1
  | succ d ih => simpa [indet,prod,pow_succ] using ih.mul (variable_word x)

variable [CharP K 29]

theorem residue_cast (i : ℤ) : (residue i : K) = (i:K) := by
  rw [residue,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  have he := congrArg (fun n : ℤ => (n:K)) (Int.emod_add_mul_ediv i 29)
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,hp,zero_mul,add_zero] using he

theorem of_residue (x : K) (i : ℤ) :
    Encodes x (residue i,residue i) (i:K) := by
  rw [← residue_cast i]
  exact constant _ _

theorem series_word (x : K) (d t : ℕ) (l : List ℤ) :
    ∃ s ≤ t + 28*l.length, Encodes x (pack d t l,s)
      (Horner.val (x^d) l + t * (x^d)^l.length) := by
  induction l with
  | nil => exact ⟨t,by simp,by simpa [pack,Horner.val,lit] using constant x t⟩
  | cons i l ih =>
    obtain ⟨s,hb,he⟩ := ih
    have hi : residue i ≤ 28 := by
      unfold residue
      omega
    have hh := (of_residue x i).add ((power_word x d).mul he)
    simp only [plus,prod,one_mul] at hh
    rw [pack,Horner.val,List.length_cons,pow_succ]
    refine ⟨residue i+s,by omega,?_⟩
    convert hh using 1
    ring

omit [CharP K 29] in
theorem monic_eq {R : Type*} [CommRing R] (x : R) (l : List ℤ) :
    Packed.monicVal x l = Horner.val x l + x^l.length := by
  induction l with
  | nil => simp [monicVal,Horner.val]
  | cons i l ih =>
    simp only [monicVal,Horner.val,ih,List.length_cons,pow_succ]; ring

theorem sound_of_root {d : ℕ} {l : List ℤ} (r : List ℤ)
    (hd : d*l.length ≤ 8192) (hl : l.length ≤ 8192) (hf : Packed.monicVal (x^d) l = 0) :
    Sound (Plan.ofList l r d) x := by
  obtain ⟨s,hb,he⟩ := series_word x d 1 l
  rw [monic_eq] at hf
  rw [Nat.cast_one,one_mul,hf] at he
  exact ⟨hd,s,by omega,he⟩

theorem Rep.series (x : K) (d : ℕ) (l : List ℤ) :
    Rep x (Elem.series c d l) (Horner.val (x^d) l) := by
  intro hv
  rw [Elem.series,decide_eq_true_eq] at hv
  obtain ⟨s,hb,he⟩ := series_word x d 0 l
  rw [Nat.cast_zero,zero_mul,add_zero] at he
  exact ⟨s,by omega,he⟩

theorem Rep.int (x : K) (i : ℤ) : Rep x (Elem.int c i) (i:K) := by
  intro _
  exact ⟨residue i,by unfold residue; omega,of_residue x i⟩

theorem Rep.eval (hu : Rep x u a) (l : List ℤ) (h : Sound c x) :
    Rep x (u.eval l) (Horner.val a l) := by
  induction l with
  | nil => exact Rep.zero _
  | cons i l ih => exact (Rep.int x i).add (hu.mul ih h) h

theorem Rep.monic (hu : Rep x u a) (l : List ℤ) (h : Sound c x) :
    Rep x (u.monic l) (Packed.monicVal a l) := by
  induction l with
  | nil => exact Rep.one _
  | cons i l ih => exact (Rep.int x i).add (hu.mul ih h) h

open Polynomial

omit [CharP K 29] in
theorem monic_eval (a : K) (l : List ℤ) :
    Polynomial.eval a (Packed.monicVal (Polynomial.X : K[X]) l) = Packed.monicVal a l := by
  induction l with
  | nil => simp [monicVal]
  | cons i l ih => simp [monicVal,ih]

theorem Rep.derived (hu : Rep x u a) (l : List ℤ) (h : Sound c x) :
    Rep x (u.derived l) (Polynomial.eval a (derivative (Packed.monicVal (Polynomial.X : K[X]) l))) := by
  induction l with
  | nil => simpa [monicVal,Elem.derived] using Rep.zero (c := c) x
  | cons i l ih =>
    rw [Elem.derived,monicVal,map_add,derivative_intCast,zero_add,derivative_mul,
      derivative_X,one_mul,Polynomial.eval_add,monic_eval,Polynomial.eval_mul,eval_X]
    exact (hu.monic l h).add (hu.mul ih h) h

end J2.Check.Lanes.Quotient
