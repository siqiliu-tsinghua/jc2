module

public import J2.Twenty345.Phase

/-! # An upper bound for one triple site with two light neighbours -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {g : ℕ} [CharP (ResidueField A) 5]

theorem shape_sum {n d l : ℕ} (h : Shape t m n d l g) :
    ∑ i ∈ t, sign m i = 7*(n:ℤ)+3*d-l-5*g := by
  rw [sum_signed,shape_card h,shape_total h]
  omega

theorem Patch.single_phase (h : Patch s x m u) (hs : Shape s m 1 0 2 g)
    (hg : g ≤ 6) (hi : i ∈ s) (hm : m i = 3) : phase s x m i ∣ 5*u^2 := by
  induction g using Nat.strong_induction_on generalizing s x u with
  | h g ih =>
  by_cases hu : u ∣ 5
  · apply (h.clock_upper hs.doubles hi).trans
    rw [show u^3 = u*u^2 from pow_succ' u 2]
    exact mul_dvd_mul_right hu _
  have hn : ¬ IsUnit u := fun e => hu e.dvd
  let t := fibre s (red x) (red x i)
  have ht : t ⊆ s := fibre_sub _ _ _
  have hh : i ∈ t := mem_fibre.mpr ⟨hi,rfl⟩
  have h₁ := (num_sub m ht 1).trans hs.singles.le
  have h₂ := (num_sub m ht 2).trans hs.doubles.le
  have h₃ := (num_sub m ht 3).trans hs.triples.le
  have h₀ := (num_sub m ht 0).trans hs.extra.le
  have hp : 0 < num t m 3 := Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨hh,hm⟩⟩
  have hm' : 5 ∣ ∑ i ∈ t, m i := h.mass hn rfl
  have hsq : (25:ℤ) ∣ ∑ i ∈ t, sign m i := h.square hu rfl
  rw [sum_signed] at hsq
  have hv : ∀ j ∈ t, m j ≤ 3 := fun j hj => h.upper j (ht hj)
  have hc := counts hv
  have hs₀ := shape_card hs
  have hh' : t.card < s.card := h.spread.small _
  have ht' : Shape t m 1 0 2 1 := ⟨hv,by omega,by omega,by omega,by omega⟩
  have hc' := shape_card ht'
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down (z := red x i) (t := t) rfl (by omega)
  have hl := ih 1 (by omega) p ht' (by decide) hh
  have hq := (f.factor (z := red x i) rfl hh hm).dvd
  have hb : size t m = 6 := by have := shape_size ht'; omega
  rw [hb] at hq
  exact hq.trans (div_step he (by omega) hl)

end J2.Twenty345
