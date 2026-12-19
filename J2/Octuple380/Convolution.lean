module

public import J2.Octuple380.Unique
public import J2.Check.Lanes.Form

/-! # Checked convolutions for the exceptional corner -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Check.Lanes
local notation "δ" => GD.radial

namespace Test
variable {e : Form.Env K}

abbrev Row := ℕ → Form

def Reads (e : Form.Env K) (F : Row) (f : K[X]) :=
  ∀ i, Form.eval e (F i) = f.coeff i

def crop (n : ℕ) (F : Row) : Row := fun i => if i ≤ n then F i else 0

def cell (l : List ℕ) : Form :=
  match l with
  | [] => 0
  | _ => .code [(1,l)]

def series (n : ℕ) (l : List (List ℕ)) : Row := crop n (fun i => cell (l[i]?.getD []))

def conv (F G : Row) : Row :=
  fun i => Form.total (fun j => F j * G (i-j)) (i+1)

def difference (F G : Row) : Row := fun i => F i-G i
def plus (F G : Row) : Row := fun i => F i+G i
def radial (F : Row) : Row := fun i => Form.int i*F i
def times (n : ℕ) (F : Row) : Row := fun i => Form.int n*F i
def seventh (F : Row) : Row :=
  fun i => if 7 ∣ i then (F (i/7)).power 7 else 0

def compare (n : ℕ) (F G : Row) :=
  (List.range n).all fun i => (F i-G i).test 7

variable {F G : Row}

theorem lift (e : Form.Env K) (F : Row) (n : ℕ) :
    ∃ f : K[X], f.natDegree ≤ n ∧ Reads e (crop n F) f := by
  let f := ∑ i ∈ Finset.range (n+1), C (Form.eval e (F i))*X^i
  have hf : Reads e (crop n F) f := by
    intro i
    unfold crop f
    rw [finsetSum_coeff]
    rw [apply_ite (Form.eval e),Form.eval_ofNat,Nat.cast_zero]
    simp
  refine ⟨f,natDegree_le_iff_coeff_eq_zero.mpr ?_,hf⟩
  intro i hi
  rw [← hf,crop,ite_eq_right (by omega),Form.eval_ofNat,Nat.cast_zero]

theorem Reads.conv (h : Reads e F f) (g' : Reads e G g) : Reads e (conv F G) (f*g) := by
  intro i
  rw [Test.conv,Form.eval_total,coeffProduct]
  exact Finset.sum_congr rfl (fun j _ => by rw [Form.eval_mul,h,g'])

theorem Reads.difference (h : Reads e F f) (g' : Reads e G g) :
    Reads e (difference F G) (f-g) := by
  intro i
  rw [Test.difference,Form.eval_sub,h,g',coeff_sub]

theorem Reads.plus (h : Reads e F f) (g' : Reads e G g) : Reads e (plus F G) (f+g) := by
  intro i
  rw [Test.plus,Form.eval_add,h,g',coeff_add]

theorem Reads.radial (h : Reads e F f) : Reads e (radial F) (δ f) := by
  intro i
  rw [Test.radial,Form.eval_mul,Form.eval_int,Int.cast_natCast,h,radial_coeff]

theorem Reads.times (h : Reads e F f) (n : ℕ) : Reads e (times n F) (n*f) := by
  intro i
  rw [Test.times,Form.eval_mul,Form.eval_int,Int.cast_natCast,h,coeff_natCast_mul]

variable [CharP K 7]

theorem Reads.seventh (h : Reads e F f) : Reads e (seventh F) (f^7) := by
  intro i
  rw [Test.seventh,← map_frobenius_expand,map_expand,coeff_expand (by decide : 0 < 7)]
  split
  · rw [Form.eval_power,h,coeff_map,frobenius_def]
  rw [Form.eval_ofNat,Nat.cast_zero]

theorem same {u v : Form} (e : Form.Env K) (h : (u-v).test 7 = true) :
    Form.eval e u = Form.eval e v := by
  have := Form.verified e (by decide : 0 < 7) (by decide) h
  rwa [Form.eval_sub,sub_eq_zero] at this

theorem Reads.agree (h : Reads e F f) (g' : Reads e G g)
    (he : compare n F G = true) : Agree n f g := by
  refine Agree.of_coeff fun i hi => ?_
  rw [← h,← g']
  exact same e (List.all_eq_true.mp he i (List.mem_range.mpr hi))

theorem Reads.recognize (h : Reads e F f) (df : f.natDegree ≤ n)
    (he : compare (n+1) (crop n G) F = true) : Reads e (crop n G) f := by
  intro i
  by_cases hi : i ≤ n
  · rw [← h]
    exact same e (List.all_eq_true.mp he i (List.mem_range.mpr (by omega)))
  rw [crop,ite_eq_right hi,Form.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

end Test

end J2.Octuple380
