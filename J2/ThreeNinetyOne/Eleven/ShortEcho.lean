module

public import J2.ThreeNinetyOne.Eleven.ShortAligned

/-! # Propagation of the low columns across a shift of seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

/-- Up to degree thirteen, multiplication by the shell repeats the
initial column at a distance of seven, with an integral error times 7. -/
structure Echo (O : ValuationSubring K) (p q : ℕ → K) : Prop where
  integral : ∀ i, q i ∈ O
  first : ∀ i < 7, p i = q i
  shift : ∀ i < 14, ∃ a ∈ O, p i = q i + 2*back 7 q i + 7*a

namespace Echo

variable {ρ σ τ φ : ℕ → K}

theorem root (hw : RedPoly O w H) : Echo O (shell K*w).coeff w.coeff := by
  have ht (i : ℕ) (hi : i < 14) :
      (shell K*w).coeff i = w.coeff i + 2*back 7 w.coeff i := by
    rw [shell,show (1+X^7:K[X])^2 = 1+2*X^7+X^14 by ring,
      add_mul,add_mul,one_mul,mul_assoc,coeff_add,coeff_add,coeff_ofNat_mul,
      coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_right (by omega : ¬ 14 ≤ i),add_zero]
    simp only [back,Nat.cast_zero]
  refine ⟨fun i => (hw.coeff i).mem,?_,?_⟩
  · intro i hi
    simp [ht i (by omega),back,show ¬7 ≤ i by omega]
  exact fun i hi => ⟨0,O.zero_mem,by simpa using ht i hi⟩

theorem add (hr : Echo O ρ σ) (ht : Echo O τ φ) :
    Echo O (fun i => ρ i+τ i) (fun i => σ i+φ i) := by
  refine ⟨fun i => O.add_mem _ _ (hr.integral i) (ht.integral i),
    fun i hi => congrArg₂ (·+·) (hr.first i hi) (ht.first i hi),?_⟩
  intro i hi
  obtain ⟨a,ha,he⟩ := hr.shift i hi
  obtain ⟨b,hb,hf⟩ := ht.shift i hi
  refine ⟨a+b,O.add_mem _ _ ha hb,?_⟩
  rw [he,hf]
  simp only [back,Nat.cast_zero]
  split <;> ring

theorem sub (hr : Echo O ρ σ) (ht : Echo O τ φ) :
    Echo O (fun i => ρ i-τ i) (fun i => σ i-φ i) := by
  refine ⟨fun i => O.sub_mem (hr.integral i) (ht.integral i),
    fun i hi => congrArg₂ (·-·) (hr.first i hi) (ht.first i hi),?_⟩
  intro i hi
  obtain ⟨a,ha,he⟩ := hr.shift i hi
  obtain ⟨b,hb,hf⟩ := ht.shift i hi
  refine ⟨a-b,O.sub_mem ha hb,?_⟩
  rw [he,hf]
  simp only [back,Nat.cast_zero]
  split <;> ring

theorem mul (hr : Echo O ρ σ) (ha : a ∈ O) :
    Echo O (fun i => a*ρ i) (fun i => a*σ i) := by
  refine ⟨fun i => O.mul_mem _ _ ha (hr.integral i),
    fun i hi => congrArg (a*·) (hr.first i hi),?_⟩
  intro i hi
  obtain ⟨b,hb,he⟩ := hr.shift i hi
  refine ⟨a*b,O.mul_mem _ _ ha hb,?_⟩
  rw [he]
  simp only [back,Nat.cast_zero]
  split <;> ring

theorem index (hr : Echo O ρ σ) (m n k : ℕ) (ha : a ∈ O) :
    Echo O (fun i => (((m*i+n:ℕ):K)-(k:K))*a*ρ i)
      (fun i => (((m*i+n:ℕ):K)-(k:K))*a*σ i) := by
  have hm (i : ℕ) : (((m*i+n:ℕ):K)-(k:K))*a ∈ O :=
    O.mul_mem _ _ (O.sub_mem ((Red.nat O _).mem) ((Red.nat O _).mem)) ha
  refine ⟨fun i => O.mul_mem _ _ (hm i) (hr.integral i),
    fun i hi => congrArg (_*·) (hr.first i hi),?_⟩
  intro i hi
  obtain ⟨b,hb,he⟩ := hr.shift i hi
  rw [he]
  by_cases hj : 7 ≤ i
  · refine ⟨(((m*i+n:ℕ):K)-(k:K))*a*b+↑(2*m)*a*σ (i-7),
      O.add_mem _ _ (O.mul_mem _ _ (hm i) hb)
        (O.mul_mem _ _ (O.mul_mem _ _ ((Red.nat O _).mem) ha) (hr.integral _)),?_⟩
    simp only [back,ite_eq_left hj,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_ofNat]
    ring
  refine ⟨_,O.mul_mem _ _ (hm i) hb,?_⟩
  simp only [back,ite_eq_right hj,Nat.cast_zero]
  ring

theorem pull (hr : Echo O ρ σ) (j : ℕ) : Echo O (back j ρ) (back j σ) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold back
    split
    · exact hr.integral _
    simp
  · intro i hi
    unfold back
    split
    · exact hr.first _ (by omega)
    rfl
  intro i hi
  by_cases hj : j ≤ i
  · obtain ⟨a,ha,he⟩ := hr.shift (i-j) (by omega)
    refine ⟨a,ha,?_⟩
    have hh : back 7 (back j σ) i = back 7 σ (i-j) := by
      simp only [back,Nat.cast_zero]
      split_ifs <;> first | rfl | omega | rw [show i-7-j=i-j-7 by omega]
    rw [hh,back,ite_eq_left hj,back,ite_eq_left hj,he]
  refine ⟨0,O.zero_mem,?_⟩
  simp [back,hj,show ¬j ≤ i-7 by omega]

theorem reduce (hr : Echo O ρ σ) (h₇ : Red O (d*7) 0) (hi : i < 14) :
    Red O (d*(ρ i-(σ i+2*back 7 σ i))) 0 := by
  obtain ⟨a,ha,he⟩ := hr.shift i hi
  obtain ⟨A,hA⟩ := Red.exists_of_mem ha
  rw [he,add_sub_cancel_left,← mul_assoc]
  simpa using h₇.mul hA

end Echo

end Short

end J2.ThreeNinetyOne.Eleven
