module

public import J2.FourHundred.QuarticOrbitReadings

/-! # The successive cutoffs at orders 26, 30 and 31 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles MomentOrder
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

namespace Run

variable {A : ℕ → K → ℕ → K}
variable (h : Run P Q f L J A)
include h

theorem light (hi : i < 30) (hz : z ∈ sites f) (he : f.rootMultiplicity z = 2)
    (hp : p ≤ 10) : A i z p = 0 := by
  have hv := h.at_site (by omega : i ≤ 31) hz hp
  rw [he] at hv
  exact weight (squared (h.source.centered z)) hv (by decide) (by omega)
    (by decide) (by omega)

theorem under (hi : i < 26) (hz : z ∈ sites f) (hp : p ≤ 10) :
    A i z p = 0 := by
  rcases h.orders hz with he|he
  · have hv := h.at_site (by omega : i ≤ 31) hz hp
    rw [he] at hv
    rcases fork_or_half (h.chart he (by decide)) with ⟨_,_,_,_,g⟩|⟨_,_,_,g⟩
    · exact g.before hi hv
    · exact g.before hi hv
  · exact h.light (by omega) hz he hp

theorem fork (hi : 26 < i) (h₀ : Past A f i) (hz : z ∈ sites f)
    (he : f.rootMultiplicity z = 4) :
    ∃ U V g t, Fork (center z P) (center z Q) U V g t := by
  refine (fork_or_half (h.chart he (by decide))).resolve_right ?_
  rintro ⟨_,_,_,g⟩
  have hv := h.at_site (by decide : 26 ≤ 31) hz (by decide : 0 ≤ 10)
  rw [he,pow_zero,one_mul,h₀ 26 hi z hz 0 (by decide)] at hv
  exact g.impossible hv

theorem upper (hi : 26 ≤ i) (hn : i ≤ 31) (h₀ : Past A f i) (hz : z ∈ sites f)
    (hp : 0 < p) (hp' : p ≤ 10) (hl : i < 31 ∨ f.rootMultiplicity z = 2 ∨ 2 ≤ p) :
    A i z p = 0 := by
  rcases h.orders hz with he|he
  · have hv := h.at_site hn hz hp'
    have ht := h.before hn h₀ hz
    rw [he] at hv ht
    rcases fork_or_half (h.chart he (by decide)) with ⟨_,_,_,_,g⟩|⟨_,_,_,g⟩
    · rcases (show 1 ≤ p from hp).eq_or_lt with rfl|hp
      · exact (g.first ht hi hn hv).mpr (by omega)
      · exact g.high ht hi hn hp hp' hv
    · rcases hi.eq_or_lt with rfl|hi
      · have hu := ht.along (by decide) (by decide) (by decide) g.path hp' le_rfl hv
        exact lower (by decide) g.tie.ap g.tie.bp
          (g.tie.first.inward_power 2) g.tie.second (p:=p) (G:=1)
          (by rwa [mul_one]) (by omega) (by omega)
      have hw := h.at_site (by decide : 26 ≤ 31) hz (by decide : 0 ≤ 10)
      rw [he,pow_zero,one_mul,h₀ 26 hi z hz 0 (by decide)] at hw
      exact (g.impossible hw).elim
  · exact first_light (squared h.source) h.values hz
      (k:=8) (by rw [order_pow h.monic.ne_zero,he]) (by decide) (by decide)
      (by omega) hn (by omega) (fun l hl => h₀ l hl z hz 0 (by decide)) hp' hp

theorem middle (hi : 26 ≤ i) (hn : i < 31) (h₀ : Past A f i)
    (hz : z ∈ sites f) (hp : p ≤ 10) : A i z p = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl|hp₀
  · by_cases hx : i < 30
    · rcases h.orders hz with he|he
      · refine h.isolate hn.le (d:=3) (by decide) (by omega) h₀
          (fun k => if k = 4 then 1 else 0) rfl (by decide) hz (by decide) (by rw [he];rfl) ?_
        intro t ht q hq hl
        rcases h.orders ht with he|he
        · simp [he] at hl
          exact h.upper hi hn.le h₀ ht hl hq (.inl hn)
        · exact h.light hx ht he hq
      · exact h.light hx hz he hp
    · refine h.isolate hn.le (d:=7) (by decide) (by omega) h₀
        (fun k => if 0 < k then 1 else 0) rfl (by decide) hz (by decide)
        (by simp [h.mem.mp hz]) ?_
      intro t ht q hq hl
      simp [h.mem.mp ht] at hl
      exact h.upper hi hn.le h₀ ht hl hq (.inl hn)
  · exact h.upper hi hn.le h₀ hz hp₀ hp (.inl hn)

theorem prior : Past A f 31 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : i < 26
    · exact fun z hz p hp => h.under hl hz hp
    exact fun z hz p hp => h.middle (by omega) hi (fun j hj => ih j hj (by omega)) hz hp

theorem impossible : False := by
  obtain ⟨z,hz,he⟩ := h.site
  have h₀ := h.prior
  obtain ⟨_,_,_,_,g⟩ := h.fork (by decide : 26 < 31) h₀ hz he
  have hp := h.before le_rfl h₀ hz
  have hv := h.at_site (by decide : 31 ≤ 31) hz (by decide : 1 ≤ 10)
  rw [he] at hp hv
  apply (lt_irrefl 31)
  apply (g.first hp (by decide) le_rfl hv).mp
  refine h.isolate le_rfl (d:=10) le_rfl (by decide) h₀
    (fun k => k/2) rfl (by decide) hz (by decide) (by rw [he]) ?_
  intro t ht q hq hl
  have := h.orders ht
  exact h.upper (by decide) le_rfl h₀ ht (by omega) hq (by omega)

end Run

end J2.FourHundred.QuarticOrbit
