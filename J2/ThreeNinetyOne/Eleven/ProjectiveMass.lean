module

public import J2.ThreeNinetyOne.Eleven.ProjectiveTerm

/-! # Low-degree sums after projective normalization -/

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


variable {B D : ResidueField O} {u : ℤ} {l : ℕ}

def mass (m k l : ℕ) (u : ℤ) (c : Array2) (r : ℕ) :=
  ∑ a ∈ triangle (min m 18), initialPart k l u c r a

abbrev Triple := ℤ × ℤ × ℤ

def render (B D : K) (k : ℕ) (v : Triple) : K :=
  (v.1:K)*D^k+(v.2.1:K)*B*D^(k-1)+(v.2.2:K)*B^2*D^(k-2)

abbrev checkPart (m k l : ℕ) (c : Array2) (r : ℕ) (v : ℤ) :=
  7 ∣ mass m k l 0 c r-v ∧ (r < k ∨ 7 ∣ mass m k l 2 c r-v)

abbrev checkEntry (m k l : ℕ) (c : Array2) (v : Triple) :=
  (∀ a ∈ triangle (min m 18), allowed k l a ∨ 7 ∣ c a) ∧
  checkPart m k l c 0 v.1 ∧ checkPart m k l c 1 v.2.1 ∧ checkPart m k l c 2 v.2.2

theorem mass_eq (h : k+l ≤ 6) (m : ℕ) (u : ℤ) (c : Array2) (r : ℕ) :
    mass m k l u c r = ∑ a ∈ triangle m, initialPart k l u c r a := by
  apply Finset.sum_subset
  · exact fun a ha => (mem_triangle _).mpr
      (((mem_triangle _).mp ha).trans (min_le_left _ _))
  intro a ha hn
  rw [mem_triangle] at ha hn
  rw [initialPart,ite_eq_right]
  unfold size at ha hn
  unfold remExp depth
  omega

theorem cast_seven [CharP K 7] {r s : ℤ} (h : 7 ∣ r-s) : (r:K) = s := by
  obtain ⟨v,hv⟩ := h
  have h₇ : (7:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have he := congrArg (Int.cast : ℤ → K) hv
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,h₇,zero_mul] at he
  exact sub_eq_zero.mp he

theorem Scale.value [CharP (ResidueField O) 7] (x : Scale O d p q B D u)
    {c : Array2} {r : ℕ} {v : ℤ} (hc : checkPart m k l c r v) :
    (mass m k l u c r:ResidueField O)*D^(k-r) = (v:ResidueField O)*D^(k-r) := by
  rcases x.choices with rfl|⟨rfl,rfl⟩
  · rw [cast_seven hc.1]
  rcases hc.2 with hr|hr
  · rw [zero_pow (by omega : k-r ≠ 0),mul_zero,mul_zero]
  rw [cast_seven hr]

theorem Scale.entry [CharP (ResidueField O) 7] (x : Scale O d p q B D u)
    {c : Array2} {v : Triple} (hk : k+l ≤ 6) (hl : l ≤ 4)
    (hc : checkEntry m k l c v) :
    Red O (d^k*q⁻¹^l*eval2 p q m c) (render B D k v) := by
  obtain ⟨ha,h₀,h₁,h₂⟩ := hc
  have hh (a : ℕ × ℕ) (he : a ∈ triangle m) := x.term c a hk (by
    by_cases ht : size a ≤ 18
    · exact ha a ((mem_triangle _).mpr (le_min ((mem_triangle _).mp he) ht))
    left
    unfold allowed remExp depth
    unfold size at ht
    omega)
  have hr := red_sum hh
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Int.cast_sum,
    ← mass_eq hk] at hr
  have hv := x.value h₀
  rw [Nat.sub_zero] at hv
  rw [eval2,Finset.mul_sum,render,mul_right_comm (v.2.1:ResidueField O) B,
    mul_right_comm (v.2.2:ResidueField O) (B^2),← hv,← x.value h₁,← x.value h₂]
  convert hr using 1
  ring

end DoublePlus

end J2.ThreeNinetyOne.Eleven
