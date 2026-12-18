module

public import J2.Twenty345.Balance

/-! # Charges at the prime seven for five triples and five simple sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

structure Small (s : Finset ι) (m : ι → ℕ) : Prop where
  upper : ∀ i ∈ s, m i ≤ 3
  triple : num s m 3 ≤ 5
  double : num s m 2 = 0
  light : num s m 1 ≤ 5
  extra : num s m 0 ≤ 6

theorem small (h : Shape s m 5 0 5 6) : Small s m :=
  ⟨h.upper,h.triples.le,h.doubles,h.singles.le,h.extra.le⟩

theorem Small.sub (h : Small s m) (ht : t ⊆ s) : Small t m :=
  ⟨fun _ hi => h.upper _ (ht hi),(num_sub m ht 3).trans h.triple,
    Nat.eq_zero_of_le_zero ((num_sub m ht 2).trans h.double.le),
    (num_sub m ht 1).trans h.light,(num_sub m ht 0).trans h.extra⟩

theorem Small.sum (h : Small s m) :
    (∑ i ∈ s, sign m i) = (7:ℤ)*num s m 3-num s m 1-5*num s m 0 := by
  rw [sum_signed]
  have := counts h.upper
  have := h.double
  omega

omit [CharP (ResidueField A) 7] in
theorem associated (h : Patch s x m u) (hi : i ∈ s) (hm : m i = 3) :
    Associated (7*gap s x i) u := by
  obtain ⟨V,hV,hv⟩ := h.clock
  have he := hv i hi
  norm_num [sign,hm] at he
  exact (Associated.of_eq he).trans (associated_mul_unit_right _ _ (hV.unit _)).symm

omit [CharP (ResidueField A) 7] in
theorem source (h : Patch s x m u) (hp : 0 < num s m 3) : 7 ∣ u := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  exact dvd_trans (dvd_mul_right _ _) (associated h hi hm).dvd

theorem units {k : ℤ} (h : ¬ (7:ℤ) ∣ k) : IsUnit (k:A) := by
  rw [← residue_ne_zero_iff_isUnit,map_intCast,Ne,CharP.intCast_eq_zero_iff _ 7]
  exact h

theorem charge (h : Patch s x m u) (hu : 7 ∣ u) (hs : Small s m)
    (ht : t = fibre s (red x) z) :
    num t m 1 = 2*num t m 0 ∨ num t m 1+7 = 2*num t m 0 := by
  have hh := hs.sub (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s)
  have hn : (7:ℤ) ∣ ∑ i ∈ t, sign m i := by
    by_contra he
    have hi := isUnit_of_dvd_unit (hu.trans (h.fibre_sum ht)) (units he)
    rw [← residue_ne_zero_iff_isUnit,map_ofNat] at hi
    exact hi (by exact_mod_cast CharP.cast_eq_zero (ResidueField A) 7)
  rw [hh.sum] at hn
  have := hh.light
  have := hh.extra
  omega

theorem balanced (h : Patch s x m u) (hu : ¬ u ∣ 7) (hs : Small s m)
    (ht : t = fibre s (red x) z) : (∑ i ∈ t, sign m i) = 0 := by
  have hd := h.fibre_sum ht
  have hh : (7:ℤ)*7 ∣ ∑ i ∈ t, sign m i := by
    by_cases hn : (7:ℤ) ∣ ∑ i ∈ t, sign m i
    · obtain ⟨k,hk⟩ := hn
      rw [hk,Int.cast_mul,Int.cast_ofNat] at hd
      rw [hk]
      by_contra he
      have hv : ¬ (7:ℤ) ∣ k := fun e => he (mul_dvd_mul_left _ e)
      exact hu (hd.trans (associated_mul_unit_right _ _ (units hv)).symm.dvd)
    exact (hu (isUnit_of_dvd_unit hd (units hn)).dvd).elim
  have hf := hs.sub (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s)
  rw [hf.sum] at hh ⊢
  have := hf.triple
  have := hf.light
  have := hf.extra
  omega

end J2.Twenty345.Seven
