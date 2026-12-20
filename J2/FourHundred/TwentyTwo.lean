module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoFourth
public import J2.FourHundred.FifteenTwoReduce

/-! # Elimination of track 22 on the fourth-order cover -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit MomentOrder
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem Run.impossible {A : ℕ → K → ℕ → K} (h : Run P Q f L J A) : False := by
  obtain ⟨z,hz,he⟩ := h.site
  obtain ⟨_,_,_,_,g⟩ := h.fourth hz he
  have hv (j : ℕ) (hj : j ≤ 23) (p : ℕ) (hp : p ≤ 10) :=
    h.at_site (by omega : j ≤ 31) hz hp
  simp only [he] at hv
  have h₀ := h.single he (i:=22) (by decide)
    (fun j hj p hp => g.before hj (hv j (by omega) p hp))
  have ht := h.before (by decide : 22 ≤ 31) h₀ hz
  rw [he] at ht
  have h₁ (p : ℕ) (hp : p ≤ 10) (hpos : 0 < p) : A 22 z p = 0 :=
    g.high ht le_rfl (by decide) (by omega) hp (hv 22 (by decide) p hp)
  have h₂ := h.one_point hz he (by decide : 22 ≤ 23) (by decide : 0 ≤ 1) le_rfl h₀ h₁
  have h₃ : Past A f 23 := by
    refine h.single he le_rfl ?_
    intro j hj p hp
    rcases (show j ≤ 22 by omega).eq_or_lt with rfl|hj'
    · rcases Nat.eq_zero_or_pos p with rfl|hp'
      · exact h₂
      exact h₁ p hp hp'
    · exact h₀ j hj' z hz p hp
  have hu := h.before (by decide : 23 ≤ 31) h₃ hz
  rw [he] at hu
  have heq := h.one_point hz he le_rfl le_rfl le_rfl h₃ fun q hq hl =>
    g.high hu (by decide) le_rfl (by omega) hq (hv 23 le_rfl q hq)
  exact g.last hu (heq ▸ hv 23 le_rfl 1 (by decide))

end J2.FourHundred.FifteenTwo

namespace J2.FourHundred

theorem track22 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (g : Routed P Q H z 2 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := FifteenTwo.input g
  obtain ⟨_,u⟩ := FifteenTwo.start h
  exact u.impossible

end J2.FourHundred
