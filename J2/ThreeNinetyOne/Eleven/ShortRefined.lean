module

public import J2.ThreeNinetyOne.Eleven.ShortControl

/-! # Integrality after division by seven and by the appropriate powers of the velocity -/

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

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Fine

theorem vanish [CharP K 7] {x : ℕ → K} (hz : x 0 = 0) (ht : x 2 = x 1)
    (hu : x 3 = 0) (hr : ∀ i < 4, form x i = 0) : ∀ i < 7, x i = 0 := by
  have h₀ := hr 0 (by decide)
  have h₁ := hr 1 (by decide)
  have h₂ := hr 2 (by decide)
  have h₃ := hr 3 (by decide)
  norm_num [form,coord,table,Finset.sum_range_succ,ht,hu,hz] at h₀ h₁ h₂ h₃
  have h₆ : x 6 = 0 := by linear_combination h₂-h₁
  have eliminate (a : K) (ha : 5*a=0) : a = 0 :=
    (mul_eq_zero.mp ha).resolve_left (char_ne 5 (by decide))
  have e₁ : x 1 = 0 := eliminate _ (by linear_combination h₁-4*h₆)
  have e₄ : x 4 = 0 := eliminate _ (by linear_combination h₃-h₆)
  have e₅ : x 5 = 0 := eliminate _ (by linear_combination h₀-8*e₁-e₄)
  intro i hi
  interval_cases i <;> first | assumption | exact ht.trans e₁

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
  (hb : Bands O (Good.dilate v⁻¹ w) β)

section

variable (s : sample O v z h d x) (obs : Observed O v z h d x)
include pr sol obs

theorem Observed.first (hi : i < 4) : form x i = 0 := by
  by_cases hz : i = 0
  · rw [hz,obs.mean]
  rw [show i = 1+(i-1) by omega]
  exact (obs.second _ (by omega : i-1 < 4)).unique (obs.low pr sol (by omega) (by omega))

include s hb in
theorem sample.unit (hn : (∀ i < 7, x i = 0) → False) : x 0 ≠ 0 := by
  intro h₀
  have hs : Red O (d*7) 0 := h₀ ▸ s.seven
  have hh := Window.triangular pr sol hb hs (fun _ hi hj => obs.differences pr sol hi hj)
  have he (i) (hi : 0 < i) (hj : i ≤ 3) : Red O (d*(band β i - base i)) (x i) := by
    have hr := (s i (by omega)).sub (hh i hi hj)
    rwa [datum,ite_eq_right hi.ne',ite_eq_right (by omega),← mul_sub,sub_sub_sub_cancel_left,sub_zero] at hr
  have h₁ := he 1 (by decide) (by decide)
  have h₂ := he 2 (by decide) (by decide)
  have h₃ := he 3 (by decide) (by decide)
  norm_num [band,base] at h₁ h₂ h₃
  have ht : x 2 = x 1 := by
    apply mul_left_cancel₀ (char_ne (K:=ResidueField O) 2 (by decide))
    have hu := (Red.ofNat O 2).mul h₂
    have hv := (hb.root.add (Red.one O)).mul h₁
    norm_num at hv
    exact hu.eq hv (by ring)
  exact hn (vanish h₀ ht (h₃.unique (Red.zero O)) (fun _ hi => obs.first pr sol hi))

end

include pr sol hb in
theorem refined [IsAlgClosed K] :
    ∃ x, x 0 = 1 ∧ sample O v z h 7⁻¹ x ∧ Observed O v z h 7⁻¹ x := by
  obtain ⟨d,x,s,hn⟩ := choose O v z h
  have hu := s.unit pr sol hb (s.observed pr sol hb) hn
  have hd := left_ne_zero_of_mul (s.seven.ne hu)
  have ht : sample O v z h 7⁻¹ (fun i => (x 0)⁻¹*x i) := by
    intro i hi
    convert (s.seven.inv hu).mul (s i hi) using 1
    field_simp
  exact ⟨_,inv_mul_cancel₀ hu,ht,ht.observed pr sol hb⟩

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
