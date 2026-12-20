module

public import J2.FourHundred.FifteenTwoReadings

/-! # The order-fifteen root cannot split at integral width -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit Polynomial Residue Poles MomentOrder
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

namespace Run

variable {A : ℕ → K → ℕ → K}
variable (h : Run P Q f L J A)
include h

theorem light (hi : i < 24) (hz : z ∈ sites f) (he : f.rootMultiplicity z = 5)
    (hp : p ≤ 10) : A i z p = 0 := by
  have hv := h.at_site (by omega : i ≤ 31) hz hp
  rw [he] at hv
  exact weight (squared (h.source.centered z)) hv (by decide) (by omega)
    (by decide) (by omega)

theorem single (he : f.rootMultiplicity z = 15) (hi : i ≤ 23)
    (hp : ∀ j < i, ∀ p ≤ 10, A j z p = 0) : Past A f i := by
  intro j hj t ht p hq
  by_cases hn : t = z
  · exact hn.symm ▸ hp j hj p hq
  rcases h.orders ht with hx|hx
  · have hu := Cover.two_orders h.monic.ne_zero hn
    rw [he,hx,h.degree] at hu
    omega
  · exact h.light (by omega) ht hx hq

theorem one_point (hz : z ∈ sites f) (he : f.rootMultiplicity z = 15)
    (hi : i ≤ 23) (hp : p ≤ 1) (hs : 22+p ≤ i) (h₀ : Past A f i)
    (hl : ∀ q ≤ 10, p < q → A i z q = 0) : A i z p = 0 := by
  refine h.isolate (by omega) (d:=p+1) (by omega) (by omega) h₀
    (fun k => if k = 15 then p+1 else 0) rfl (by simp) hz (by omega) (by rw [he];rfl) ?_
  intro t ht q hq hq'
  by_cases hn : t = z
  · subst t
    simp only [he,↓reduceIte] at hq'
    exact hl q hq hq'
  rcases h.orders ht with hx|hx
  · have hu := Cover.two_orders h.monic.ne_zero hn
    rw [he,hx,h.degree] at hu
    omega
  · exact h.light (by omega) ht hx hq

theorem exclude_integral {L' : K[X]} (hz : z ∈ sites f) (he : f.rootMultiplicity z = 15)
    (g : Integral (center z P) (center z Q) U V L' a) : False := by
  have hv (j : ℕ) (hj : j ≤ 23) (p : ℕ) (hp : p ≤ 10) :=
    h.at_site (by omega : j ≤ 31) hz hp
  simp only [he] at hv
  have h₀ := h.single he (i:=22) (by decide)
    (fun j hj p hp => g.before hj (hv j (by omega) p hp))
  have ht := h.before (by decide : 22 ≤ 31) h₀ hz
  rw [he] at ht
  have h₁ (p : ℕ) (hp : p ≤ 10) (hpos : 0 < p) : A 22 z p = 0 := by
    rcases (show 1 ≤ p from hpos).eq_or_lt with rfl|hp'
    · exact (g.first ht le_rfl (by decide) (hv 22 (by decide) 1 hp)).mpr (by decide)
    · exact g.high ht le_rfl (by decide) hp' hp (hv 22 (by decide) p hp)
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
  apply (lt_irrefl 23)
  apply (g.first hu (by decide) le_rfl (hv 23 le_rfl 1 (by decide))).mp
  exact h.one_point hz he le_rfl le_rfl le_rfl h₃ fun q hq hl =>
    g.high hu (by decide) le_rfl hl hq (hv 23 le_rfl q hq)

theorem fourth (hz : z ∈ sites f) (he : f.rootMultiplicity z = 15) :
    ∃ U V g T, Fourth (center z P) (center z Q) U V g T := by
  refine (FifteenTwo.resolve (h.chart he (by decide))).resolve_left ?_
  rintro ⟨_,_,_,_,g⟩
  exact h.exclude_integral hz he g

end Run

end J2.FourHundred.FifteenTwo
