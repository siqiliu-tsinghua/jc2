module

public import J2.Twenty345.Patch

/-! # Unit factors, divisibility and the second power of five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable [CharP (ResidueField A) 5]

theorem red_five (A : ValuationSubring K) [CharP (ResidueField A) 5] :
    residue A 5 = 0 := by
  rw [map_ofNat]
  exact_mod_cast CharP.cast_eq_zero (ResidueField A) 5

theorem low_five (A : ValuationSubring K) [CharP (ResidueField A) 5] : ¬IsUnit (5:A) := by
  rw [← residue_ne_zero_iff_isUnit,red_five]
  exact fun h => h rfl

theorem five_int {k : ℤ} (h : ¬ (5:ℤ) ∣ k) : IsUnit (k:A) := by
  rw [← residue_ne_zero_iff_isUnit,map_intCast,Ne,CharP.intCast_eq_zero_iff _ 5]
  exact h

theorem square_of_sum {k : ℤ} (hu : ¬u ∣ 5) (hk : u ∣ (k:A)) : (25:ℤ) ∣ k := by
  by_cases h : (5:ℤ) ∣ k
  · obtain ⟨j,rfl⟩ := h
    by_contra hn
    have hv : ¬ (5:ℤ) ∣ j := by omega
    rw [Int.cast_mul,Int.cast_ofNat] at hk
    exact hu (dvd_trans hk (associated_mul_unit_right _ _ (five_int hv)).symm.dvd)
  exact False.elim (hu (isUnit_of_dvd_unit hk (five_int h)).dvd)

omit [CharP (ResidueField A) 5] in
theorem five_scale {i' : ℕ} (hu : u ∣ 5) (he : u = d^i'*v) (hi : i' ≠ 0)
    (hd : residue A d = 0) (hn : u ≠ 0) : ¬ (5:A) ∣ v := by
  rintro ⟨r,hr⟩
  obtain ⟨b,hb⟩ := hu
  rw [hb] at hr
  have hh : u * 1 = u * (d^i'*b*r) := by
    calc
      u*1 = d^i'*v := by rw [mul_one,← he]
      _ = _ := by rw [hr]; ring
  have h := congrArg (residue A) (mul_left_cancel₀ hn hh)
  rw [map_one,map_mul,map_mul,map_pow,hd,zero_pow hi,zero_mul,zero_mul] at h
  exact one_ne_zero h

namespace Patch
variable (h : Patch s x m u)
include h

theorem square (hu : ¬u ∣ 5) (ht : t = fibre s (red x) z) : (25:ℤ) ∣ ∑ i ∈ t, sign m i :=
  square_of_sum hu (h.fibre_sum ht)

omit [CharP (ResidueField A) 5] in
theorem extra_alone (hu : u ∣ 5) (ht : t = fibre s (red x) z) (hc : 1 < t.card) :
    num t m 0 = 0 := by
  obtain ⟨y,a,d,v,l,he,p⟩ := h.down ht hc
  by_contra hn
  exact five_scale hu he (by omega) l.small h.ne (p.five_dvd (Nat.pos_of_ne_zero hn))

theorem square_scale (hu : ¬u ∣ 5) (hc : s.card = 11 ∨ s.card = 16) :
    Associated u (25:A) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
  have flat : FlatTest s (red x) := by
    rcases hc with h'|h'
    · exact h.spread.flat_double (p := 5) h'
    exact h.spread.flat_triple (p := 5) h' (by
      have hh : IsUnit ((2:ℤ):A) := five_int (by decide)
      simpa only [map_ofNat,Int.cast_ofNat] using (residue_ne_zero_iff_isUnit _).mpr hh)
  obtain ⟨a,ha,d,hd,he⟩ := hv.unit_of_flat h.distinct hb' hb h.spread flat
  obtain ⟨k,hk⟩ := h.square hu (z := a) rfl
  rw [hk,Int.cast_mul,Int.cast_ofNat] at he
  have hk₀ : k ≠ 0 := fun hx => mul_ne_zero h.ne hd.ne_zero
    (by rw [← he,hx,Int.cast_zero,mul_zero])
  have hl := h.spread.small a
  have hh : ∑ i ∈ fibre s (red x) a, m i ≤ (fibre s (red x) a).card * 3 := by
    simpa using Finset.sum_le_card_nsmul (fibre s (red x) a) m 3
      (fun j hj => h.upper j (mem_fibre.mp hj).1)
  rw [sum_signed] at hk
  have hd' : ¬ (5:ℤ) ∣ k := by omega
  have hr := associated_mul_unit_right u _ hd
  rw [← he] at hr
  exact hr.trans (associated_mul_unit_right _ _ (five_int hd')).symm

theorem positive (hc : s.card = 16) (ht : (∑ i ∈ s, m i) = 20) :
    ∃ z ∈ s.image (red x), 0 < ∑ i ∈ fibre s (red x) z, sign m i := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨V,⟨b,hb,hb'⟩,hv⟩ := h.clock
  have hn : (2 : ResidueField A) ≠ 0 := by
    have hh : IsUnit ((2:ℤ):A) := five_int (by decide)
    simpa only [map_ofNat,Int.cast_ofNat] using (residue_ne_zero_iff_isUnit _).mpr hh
  obtain ⟨a,ha,d,hd,he⟩ := hv.unit_of_flat h.distinct hb' hb h.spread (h.spread.flat_triple hc hn)
  apply positive_fibre (by rw [sum_signed,ht,hc]; decide)
  refine ⟨a,ha,fun hz => mul_ne_zero h.ne hd.ne_zero ?_⟩
  rw [← he,hz,Int.cast_zero]

end Patch

end J2.Twenty345
