module

public import J2.ClockReduction.Localize

/-! # A residue class retaining the full scale of a signed root configuration -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {ι F : Type*} [Field F] {s : Finset ι} {x : ι → F} {p : ℕ}

theorem fibres_dvd {q : Polynomial F} (h : ∀ a ∈ s.image x, sites (fibre s x a) x ∣ q) :
    sites s x ∣ q := by
  have he : ∏ z ∈ s.image x, sites (fibre s x z) x = sites s x :=
    Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi) _
  rw [← he]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro a _ b _ hn
  change IsCoprime (sites _ _) (sites _ _)
  rw [sites_fibre,sites_fibre]
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))).pow

def FlatTest (s : Finset ι) (x : ι → F) : Prop :=
  ∃ R : Polynomial F, R.natDegree = s.card-1 ∧
    ∀ a, sites (fibre s x a) x ∣ R-C (R.eval a)

theorem Spread.leading_of_flat {b : F} (h : Spread s x)
    (hp : FlatTest s x) (hb : b ≠ 0) (U : F → Polynomial F)
    (hd : ∀ a ∈ s.image x, (U a).natDegree < (fibre s x a).card)
    (hn : ∀ a ∈ s.image x, (U a).eval a ≠ 0)
    (hu : ∀ a ∈ s.image x, sites (fibre s x a) x ∣
      U a * sites (s \ fibre s x a) x - C b) :
    ∃ a ∈ s.image x, (U a).coeff ((fibre s x a).card-1) ≠ 0 := by
  obtain ⟨R,hR,he⟩ := hp
  let g (a : F) := C (R.eval a)*(U a*sites (s \ fibre s x a) x)
  have hh : sites s x ∣ ∑ a ∈ s.image x, g a - C b*R := by
    apply fibres_dvd
    intro a ha
    rw [← Finset.sum_erase_add _ _ ha,add_sub_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro z hz
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      apply Finset.prod_dvd_prod_of_subset
      intro i hi
      obtain ⟨hi,hx⟩ := mem_fibre.mp hi
      refine Finset.mem_sdiff.mpr ⟨hi,fun hj => ?_⟩
      exact (Finset.mem_erase.mp hz).1 ((mem_fibre.mp hj).2.symm.trans hx)
    unfold g
    rw [show C (R.eval a)*(U a*sites (s \ fibre s x a) x)-C b*R =
      C (R.eval a)*(U a*sites (s \ fibre s x a) x-C b)-C b*(R-C (R.eval a)) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right (hu a ha) _) (dvd_mul_of_dvd_right (he a) _)
  by_contra! hl
  have hc := h.pair
  have hl' : (∑ a ∈ s.image x, g a).natDegree ≤ s.card-2 := by
    apply natDegree_sum_le_of_forall_le
    intro a ha
    have hv : U a ≠ 0 := fun hz => hn a ha (by rw [hz,eval_zero])
    have ht : (U a).natDegree ≠ (fibre s x a).card-1 := by
      intro ht
      exact (leadingCoeff_ne_zero.mpr hv) (by rw [← coeff_natDegree,ht,hl a ha])
    have := hd a ha
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [sites_degree,Finset.card_sdiff_of_subset (fibre_sub _ _ _)]
    have := h.small a
    omega
  have hu' := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hh
    ((natDegree_sub_le _ _).trans_lt (by rw [sites_degree,natDegree_C_mul hb,hR]; omega)))
  rw [hu',natDegree_C_mul hb,hR] at hl'
  omega

theorem Spread.leading [CharP F p] [Fact p.Prime] {b : F} (h : Spread s x)
    (hp : s.card ≤ p+1) (hb : b ≠ 0) (U : F → Polynomial F)
    (hd : ∀ a ∈ s.image x, (U a).natDegree < (fibre s x a).card)
    (hn : ∀ a ∈ s.image x, (U a).eval a ≠ 0)
    (hu : ∀ a ∈ s.image x, sites (fibre s x a) x ∣
      U a * sites (s \ fibre s x a) x - C b) :
    ∃ a ∈ s.image x, (U a).coeff ((fibre s x a).card-1) ≠ 0 :=
  h.leading_of_flat (h.flat hp) hb U hd hn hu

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    {y : ι → A} {w : ι → ℤ} {V : Polynomial A} {c : A} {b : ResidueField A}

theorem Signed.unit_of_flat
    (h : Signed s y w c V) (hi : Set.InjOn y s)
    (hb : V.map (residue A) = C b) (bn : b ≠ 0)
    (hs : Spread s (red y)) (hp : FlatTest s (red y)) :
    ∃ a ∈ s.image (red y), ∃ d : A, IsUnit d ∧
      ((∑ i ∈ fibre s (red y) a, w i : ℤ) : A) = c*d := by
  choose! U hd _ hu he hn using fun a (ha : a ∈ s.image (red y)) => h.restrict hi hb bn ha
  obtain ⟨a,ha,hv⟩ := hs.leading_of_flat hp bn (fun a => (U a).map (residue A))
    (fun a ha => natDegree_map_le.trans_lt (hd a ha)) hn he
  rw [coeff_map] at hv
  exact ⟨a,ha,_,(residue_ne_zero_iff_isUnit _).mp hv,hu a ha⟩

theorem Signed.unit [CharP (ResidueField A) p] [Fact p.Prime]
    (h : Signed s y w c V) (hi : Set.InjOn y s)
    (hb : V.map (residue A) = C b) (bn : b ≠ 0)
    (hs : Spread s (red y)) (hp : s.card ≤ p+1) :
    ∃ a ∈ s.image (red y), ∃ d : A, IsUnit d ∧
      ((∑ i ∈ fibre s (red y) a, w i : ℤ) : A) = c*d := by
  exact h.unit_of_flat hi hb bn hs (hs.flat hp)

end J2.ClockReduction
