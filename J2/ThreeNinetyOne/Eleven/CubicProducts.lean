module

public import J2.ThreeNinetyOne.Eleven.Cubic

/-! # Products of the cubic coefficient expansions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


abbrev Array2 := ℕ × ℕ → ℤ

def entries (n i : ℕ) (a : ℕ × ℕ) : ℕ := if size a ≤ i then entry n i a else 0

def powers (n i : ℕ) : Array2 := fun a => entries n i a

def derivSlot (i : ℕ) : Array2 := fun a => (i*entries 70 i a / 70:ℕ)

def eval2 (p q : K) (m : ℕ) (c : Array2) : K :=
  ∑ a ∈ triangle m, (c a:K)*p^a.1*q^a.2

theorem eval_powers (p q : K) (hi : i ≤ m) (hn : i/2 ≤ n) :
    eval2 p q m (powers n i) = (cubic p q^n).coeff i := by
  have hm : triangle i ⊆ triangle m :=
    fun a ha => (mem_triangle a).mpr (((mem_triangle a).mp ha).trans hi)
  rw [cubic_coeff p q hn,eval2,← Finset.sum_subset hm (by
    intro a _ ha
    rw [mem_triangle] at ha
    simp [powers,entries,ha])]
  exact Finset.sum_congr rfl fun a ha => by
    simp only [powers,entries,ite_eq_left ((mem_triangle _).mp ha),Int.cast_natCast]

set_option maxHeartbeats 2200000 in
theorem slot_exact :
    ∀ i ∈ Finset.Icc 39 44, ∀ a ∈ triangle 44, 70 ∣ i * entries 70 i a := by
  decide +kernel

theorem eval_deriv [CharZero K] (p q : K) (hi : 39 ≤ i) (hi' : i ≤ 44) :
    eval2 p q 44 (derivSlot i) = (cubic p q^69*GD.radial (cubic p q)).coeff i := by
  have he : GD.radial (cubic p q^70) = C 70*(cubic p q^69*GD.radial (cubic p q)) := by
    rw [GD.radial,GD.radial,derivative_pow,Nat.cast_ofNat]
    ring
  have hh := congrArg (fun f : K[X] => f.coeff i) he
  rw [GD.radial_coeff,coeff_C_mul,← eval_powers p q hi' (by omega)] at hh
  apply mul_left_cancel₀ (by norm_num : (70:K) ≠ 0)
  rw [← hh,eval2,eval2,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have h := congrArg (Nat.cast : ℕ → K)
    (Nat.mul_div_cancel' (slot_exact i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) a ha))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at h
  simp only [derivSlot,powers,Int.cast_natCast]
  linear_combination p^a.1*q^a.2*h

def translate (b : ℕ × ℕ) (c : Array2) : Array2 := fun a =>
  if b ≤ a ∧ size (a-b) ≤ 44 then c (a-b) else 0

def convolution (u v : Array2) : Array2 := fun a =>
  ∑ b ∈ triangle 5, u b*translate b v a

theorem eval_translate (p q : K) (c : Array2) {b : ℕ × ℕ} (hb : b ∈ triangle 5) :
    eval2 p q 49 (translate b c) = (p^b.1*q^b.2)*eval2 p q 44 c := by
  classical
  let s := (triangle 49).filter fun a => b ≤ a ∧ size (a-b) ≤ 44
  have he : eval2 p q 49 (translate b c) =
      ∑ a ∈ s, (translate b c a:K)*p^a.1*q^a.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    simp only [Finset.mem_filter,ha,true_and] at hn
    simp [translate,hn]
  have hb' (a : ℕ × ℕ) : b ≤ b+a := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have cut (a : ℕ × ℕ) : b+a-b = a := Prod.ext (Nat.add_sub_cancel_left ..) (Nat.add_sub_cancel_left ..)
  rw [he,eval2,Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun a _ => b+a)
  · intro a ha
    rw [mem_triangle] at ha hb
    have hl := hb' a
    simp only [s,Finset.mem_filter,mem_triangle,hl,cut,ha,and_true]
    unfold size at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  · exact fun _ _ _ _ => add_left_cancel
  · intro a ha
    have hu := (Finset.mem_filter.mp ha).2
    exact ⟨a-b,(mem_triangle _).mpr hu.2,Prod.ext (Nat.add_sub_of_le hu.1.1) (Nat.add_sub_of_le hu.1.2)⟩
  intro a ha
  rw [mem_triangle] at ha
  rw [translate,ite_eq_left (by rw [cut]; exact ⟨hb' a,ha⟩),
    cut,Prod.fst_add,Prod.snd_add,pow_add,pow_add]
  ring

theorem eval_convolution (p q : K) (u v : Array2) :
    eval2 p q 49 (convolution u v) = eval2 p q 5 u*eval2 p q 44 v := by
  rw [eval2,eval2,Finset.sum_mul]
  simp only [convolution,Int.cast_sum,Finset.sum_mul,Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mul_assoc _ (q^b.2),mul_assoc,← mul_assoc (p^b.1),← eval_translate p q v hb,
    eval2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end DoublePlus

end J2.ThreeNinetyOne.Eleven
