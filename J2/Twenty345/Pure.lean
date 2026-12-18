module

public import J2.Twenty345.SinglePhase

/-! # A pure cluster of five triples with at most two complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

theorem Patch.pure (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 2)
    (hs : Shape s m 5 0 0 g) (hg : 0 < g) (hg' : g ≤ 2) :
    u ∣ 5 ∧ (B.map (residue A)).natDegree = g := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num s m 3 by rw [hs.triples]; decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  let t := fibre s (red x) (red x i)
  have ht : t ⊆ s := fibre_sub _ _ _
  have hp : 0 < num t m 3 := Finset.card_pos.mpr
    ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hm⟩⟩
  have h₁ := (num_sub m ht 1).trans hs.singles.le
  have h₂ := (num_sub m ht 2).trans hs.doubles.le
  have h₃ := (num_sub m ht 3).trans hs.triples.le
  have hv : ∀ j ∈ t, m j ≤ 3 := fun j hj => h.upper j (ht hj)
  have hc := counts hv
  have hn := h.five_dvd (hs.extra.symm ▸ hg)
  have hm' : 5 ∣ ∑ j ∈ t, m j :=
    h.mass (fun e => low_five A (isUnit_of_dvd_unit hn e)) rfl
  have hh : t.card < s.card := h.spread.small _
  have he := shape_card hs
  have h₃' : num t m 3 = 5 := by interval_cases hx : num t m 3 <;> omega
  have hu : u ∣ 5 := by
    by_contra hr
    have hd : (25:ℤ) ∣ ∑ j ∈ t, sign m j := h.square hr rfl
    rw [sum_signed] at hd
    omega
  have hs' : Shape t m 5 0 0 0 :=
    ⟨hv,h₃',by omega,by omega,h.extra_alone hu rfl (by omega)⟩
  exact ⟨hu,h.five_degree l hb hs hg' rfl hs' hu⟩

omit [CharP (ResidueField A) 5] in
theorem scale_conflict (hu : Associated u 25) (hv : v ∣ 5) (he : u = d^6*v)
    (hd : d ≠ 0) (hs : residue A d = 0) (hn : v ≠ 0)
    (h : d^22*v^2 ∣ 5*u^2) : False := by
  have h₅ : (5:A) ≠ 0 := by
    intro hz
    have hu' : u ≠ 0 := he.symm ▸ mul_ne_zero (pow_ne_zero _ hd) hn
    exact hu' (hu.eq_zero_iff.mpr (by rw [show (25:A) = 5*5 by norm_num,hz,zero_mul]))
  have hdiv : 5 ∣ d^6 := by
    have hl := hu.symm.dvd.trans (show u ∣ d^6*5 by rw [he]; exact mul_dvd_mul_left _ hv)
    rw [show (25:A) = 5*5 by norm_num,mul_dvd_mul_iff_right h₅] at hl
    exact hl
  rw [he,mul_pow,← mul_assoc,mul_dvd_mul_iff_right (pow_ne_zero _ hn),
    ← pow_mul,show 6*2 = 12 by decide] at h
  have hh : d^22 ∣ d^18 := h.trans (by
    rw [show d^18 = d^6*d^12 by ring]
    exact mul_dvd_mul_right hdiv _)
  rw [show d^22 = d^4*d^18 by ring] at hh
  have hi : d^4 ∣ 1 := (mul_dvd_mul_iff_right (pow_ne_zero 18 hd)).mp (by rw [one_mul]; exact hh)
  have hi' := (residue_ne_zero_iff_isUnit _).mpr (isUnit_iff_dvd_one.mpr hi)
  rw [map_pow,hs,zero_pow (by decide : 4 ≠ 0)] at hi'
  exact hi' rfl

end J2.Twenty345
