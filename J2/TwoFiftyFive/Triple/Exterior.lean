module

public import J2.TwoFiftyFive.Triple.Selection

/-! # The unique exterior component and its fourth-order separation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι : Type*} [Field K] {A : ValuationSubring K} {s t : Finset ι}
  {x y : ι → A} {m : ι → ℕ} {a b d u η : A}

theorem Shape.nine (h : Shape t m 4 1 0 4) : t.card = 9 ∧ (∑ i ∈ t, m i) = 14 := by
  have hh := counts h.upper
  rw [h.triples,h.doubles,h.singles,h.extra] at hh
  exact hh

/-- The three sites outside the positive component have total weight −11.
Their common reduction even persists modulo the fourth power of the local scale. -/
structure Exterior (s t : Finset ι) (x : ι → A) (m : ι → ℕ) (a d b η : A) : Prop where
  sub : t ⊆ s
  card : (s \ t).card = 3
  weight : ∑ j ∈ s \ t, sign m j = -11
  power : ∑ j ∈ s \ t, exponent (m j) = 3
  unit : IsUnit (a-b)
  scale : d = (a-b)*η
  close : ∀ j ∈ s \ t, η^4 ∣ x j-b
  ne : η ≠ 0
  small : residue A η = 0
  divides : η^4 ∣ (11:A)

theorem outside_scale {r : Finset ι} {v : ι → A} {f : A}
    (ht : Resolved t x y (sign m) u a d) (hr : Resolved r x v (sign m) u b f)
    (ht' : t.card = 9) (hr' : r.card = 3) : d^4 ∣ f := by
  have he := (scale_value hr).symm.trans (scale_value ht)
  rw [hr',ht',show (3:ℕ)-1 = 2 by rfl,show (9:ℕ)-1 = 4*2 by rfl,pow_mul] at he
  have hv := (sq_eq_sq₀ zero_le zero_le).mp he
  obtain ⟨w,hw⟩ := (A.valuation_le_iff (A.subtype f) (A.subtype (d^4))).mp
    (by rw [map_pow,map_pow]; exact hv.le)
  exact ⟨w,A.subtype_injective (by rw [mul_comm,map_mul]; exact hw.symm)⟩

variable [CharP (ResidueField A) 11] {z : ResidueField A}

theorem exterior (h : Distribution s m) (g : Configuration s x (sign m) u 11)
    (hd : Resolved t x y (sign m) u a d) (ha : residue A a = z)
    (ht : t = fibre s (red x) z) (hs : Shape t m 4 1 0 4) :
    ∃ b η : A, Exterior s t x m a d b η := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have hc : (s \ t).card = 3 := by rw [Finset.card_sdiff_of_subset ht',h.count,hs.nine.1]
  have hm : ∑ j ∈ s \ t, m j = 1 := by
    have := Finset.sum_sdiff (f := m) ht'
    rw [hs.nine.2,h.total] at this
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (s \ t).card by omega)
  obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
  have hne : red x i ≠ z := fun h => hit (ht.symm ▸ mem_fibre.mpr ⟨his,h⟩)
  let r := fibre s (red x) (red x i)
  have hr : r ⊆ s \ t := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_fibre.mp hj
    refine Finset.mem_sdiff.mpr ⟨hj,fun h => hne (he.symm.trans ?_)⟩
    exact (mem_fibre.mp (ht ▸ h : j ∈ fibre s (red x) z)).2
  have hp : r.card = 3 := by
    have h₁ : 0 < r.card := Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨his,rfl⟩⟩
    have h₂ := (Finset.card_le_card hr).trans_eq hc
    have h₃ := (Finset.sum_le_sum_of_subset (f := m) hr).trans_eq hm
    have h₄ := g.dvd (Finset.mem_image_of_mem (red x) his)
    rw [sum_signed] at h₄
    change (11:ℤ) ∣ 4*((∑ i ∈ r, m i : ℕ):ℤ)-5*r.card at h₄
    obtain ⟨k,hk⟩ := h₄
    have hkn : k = -1 := by omega
    omega
  have he : r = s \ t := Finset.eq_of_subset_of_card_le hr (by omega)
  obtain ⟨v,b,f,hb,hf⟩ := g.resolve (z := red x i) (show 1 < r.card by omega)
  have hv := outside_scale hd hf hs.nine.1 hp
  have hu : IsUnit (a-b) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,ha,hb]
    exact sub_ne_zero.mpr hne.symm
  obtain ⟨η,hη⟩ := (hu.dvd (a := d))
  have hdv : η^4 ∣ d^4 := pow_dvd_pow_of_dvd (by rw [hη]; exact dvd_mul_left ..) _
  refine ⟨b,η,ht',hc,?_,?_,hu,hη,?_,?_,?_,?_⟩
  · rw [sum_signed,hc,hm]; norm_num
  · have he := sum_exponent (s := s \ t) (fun j hj => h.upper j (Finset.mem_sdiff.mp hj).1)
    omega
  · intro j hj
    rw [← he] at hj
    rw [hf.scale j hj,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (hdv.trans hv) _
  · intro h
    exact hd.ne (by rw [hη,h,mul_zero])
  · have hx := hd.small
    rw [hη,map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left ((residue_ne_zero_iff_isUnit _).mpr hu)
  obtain ⟨w,hw,hw'⟩ := g.signed.scale_prime g.distinct g.spread g.count g.bound g.ne
  obtain ⟨q,_,hq⟩ := hd.size
  rw [hs.nine.1] at hq
  norm_num at hw'
  apply hw.dvd_mul_right.mp
  rw [← hw',hq]
  exact dvd_mul_of_dvd_left (hdv.trans (pow_dvd_pow d (by decide))) _

end J2.TwoFiftyFive.Triple
