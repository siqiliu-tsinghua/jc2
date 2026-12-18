module

public import J2.Twenty345.FiveLift

/-! # Frobenius and the degree of the numerator above a pure fivefold cluster -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem part_empty {R : Type*} [CommRing R] (y : ι → R) {k : ℕ} (h : num s m k = 0) :
    part s y m k = 1 := by rw [part,Finset.card_eq_zero.mp h,sites,Finset.prod_empty]

theorem fifth_dvd {F : Type*} [Field F] [CharP F 5] (P : F[X]) (z : F) :
    (X-C z)^5 ∣ P^5-C (P.eval z)^5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← sub_pow_char]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp)) _

theorem Patch.five_square (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 2)
    (ht : t = fibre s (red x) z) (hs : Shape t m 5 0 0 0)
    (hu : u ∣ 5) :
    let f := part s (red x) m
    ∃ b k : ResidueField A, b ≠ 0 ∧ k ≠ 0 ∧
      (X-C z)^5 ∣ C b*(B.map (residue A))^2*(f 2)^4*f 1-C k*(f 0)^2 := by
  obtain ⟨hv,H,k,⟨e,he,hH⟩,hk,hd⟩ := h.five_lift l hb ht hs hu
  have hc := (Shape.all_five hs).1
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have hz := (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  have hr : (B.map (residue A)).eval z ≠ 0 := by
    rw [← hz,red,Function.comp_apply,eval_map_apply,residue_ne_zero_iff_isUnit]
    exact hv i hi
  refine ⟨_,_,mul_ne_zero (pow_ne_zero 5 hr) he,(residue_ne_zero_iff_isUnit _).mpr hk,?_⟩
  have hh := Polynomial.map_dvd (residue A) hd
  rw [ht] at hc hh
  rw [sites_map,sites_fibre,hc] at hh
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,part_map,map_C,hH] at hh
  let q := part s (red x) m
  let R := B.map (residue A)
  have hv' := dvd_mul_of_dvd_left (fifth_dvd R z)
    (R^2*((q 2)^4*q 1*C e))
  convert dvd_sub hh hv' using 1
  simp only [map_mul,map_pow]
  unfold R q red
  ring

theorem Patch.five_degree {g : ℕ} (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree ≤ 2) (hs : Shape s m 5 0 0 g) (hg : g ≤ 2)
    (ht : t = fibre s (red x) z) (hs' : Shape t m 5 0 0 0)
    (hu : u ∣ 5) : (B.map (residue A)).natDegree = g := by
  obtain ⟨b,k,hb',hk,hd⟩ := h.five_square l hb ht hs' hu
  rw [part_empty _ hs.doubles,part_empty _ hs.singles,one_pow,mul_one,mul_one] at hd
  let G := part s (red x) m 0
  let R := B.map (residue A)
  have he : G.natDegree = g := (part_degree ..).trans hs.extra
  have hr : R.natDegree ≤ 2 := natDegree_map_le.trans hb
  have hx : C b * R^2 = C k * G^2 := by
    apply sub_eq_zero.mp
    by_contra hn
    have h' := (natDegree_le_of_dvd hd hn).trans (natDegree_sub_le ..)
    change _ ≤ max (C b * R^2).natDegree (C k * G^2).natDegree at h'
    rw [natDegree_pow,natDegree_X_sub_C,natDegree_C_mul hb',natDegree_C_mul hk,
      natDegree_pow,natDegree_pow,he] at h'
    omega
  have hh := congrArg natDegree hx
  rw [natDegree_C_mul hb',natDegree_C_mul hk,natDegree_pow,natDegree_pow,he] at hh
  change R.natDegree = g
  omega

end J2.Twenty345
