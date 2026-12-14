module

public import J2.Ninefold.Reduction

/-! # A maximal deviation including the prime, valid for nondiscrete valuations -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD

open IsLocalRing
open scoped Classical

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] {z t : A}
    {U E : Polynomial A} {i : ℕ}

/-- A common divisor, itself one of the finitely many deviations. -/
theorem dominant (s : Finset A) (hs : s.Nonempty) :
    ∃ z ∈ s, ∀ x ∈ s, z ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases he : s.Nonempty
    · obtain ⟨z,hz,hd⟩ := ih he
      rcases ValuationRing.dvd_total a z with h|h
      · refine ⟨a,Finset.mem_insert_self _ _,fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact dvd_refl _
        exact h.trans (hd x hx)
      refine ⟨z,Finset.mem_insert_of_mem hz,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact h
      exact hd x hx
    simp [Finset.not_nonempty_iff_eq_empty.mp he]

structure Deviation (U E : Polynomial A) (z t : A) : Prop where
  nz : z ≠ 0
  small : residue A z = 0
  prime : 11 = z*t
  agree : Agree 22 U (series kFive+C z*E)
  nonzero : residue A t ≠ 0 ∨ ∃ i < 22, residue A (E.coeff i) ≠ 0

theorem deviation [CharZero A] [CharP (ResidueField A) 11]
    (h : ∀ i < 22, residue A (U.coeff i) = (kFive i:ResidueField A)) :
    ∃ E z t, Deviation U E z t := by
  let d := fun i => U.coeff i-(kFive i:A)
  let s := insert (11:A) ((Finset.range 22).image d)
  have hs : (11:A) ∈ s := Finset.mem_insert_self ..
  obtain ⟨z,hz,hd⟩ := dominant s ⟨11,hs⟩
  obtain ⟨t,ht⟩ := hd 11 hs
  have hn : z ≠ 0 := by intro he; rw [he,zero_mul] at ht; norm_num at ht
  have hp i (hi : i < 22) : z ∣ d i := hd _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem d (Finset.mem_range.mpr hi)))
  choose! e he using hp
  let E := ∑ i ∈ Finset.range 22, C (e i)*X^i
  have hc (i : ℕ) (hi : i < 22) : E.coeff i = e i := by simp [E,finsetSum_coeff,hi]
  have hv : residue A z = 0 := by
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [map_ofNat,← Nat.cast_ofNat,CharP.cast_eq_zero _ 11]
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [show d i = _ from rfl,map_sub,map_intCast,h i (Finset.mem_range.mp hi),sub_self]
  refine ⟨E,z,t,hn,hv,ht,Agree.of_coeff ?_,?_⟩
  · intro i hi
    rw [coeff_add,coeff_series _ i hi,coeff_C_mul,hc i hi,← he i hi]
    exact (add_sub_cancel _ _).symm
  rcases Finset.mem_insert.mp hz with rfl|hz
  · left
    have ht' : t = 1 := mul_left_cancel₀ hn (ht.symm.trans (mul_one _).symm)
    simp [ht']
  obtain ⟨i,hi,hz⟩ := Finset.mem_image.mp hz
  have hi' := Finset.mem_range.mp hi
  have hu : e i = 1 := mul_left_cancel₀ hn ((he i hi').symm.trans (hz.trans (mul_one _).symm))
  exact Or.inr ⟨i,hi',by simp [hc i hi',hu]⟩

theorem Deviation.coeff (h : Deviation U E z t) (hi : i < 22) :
    U.coeff i = (kFive i:A)+z*E.coeff i := by
  rw [h.agree.coeff hi,coeff_add,coeff_series _ i hi,coeff_C_mul]

end J2.Ninefold
