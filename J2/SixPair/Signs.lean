module

public import J2.SixPair.Relations
public import J2.SixPair.Amplitude

/-! # The light coefficients are integral and the two signs are incompatible -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K] {u v : K} {O : ValuationSubring K} {t : ResidueField O}

def reciprocal {R : Type*} [CommRing R] (u w : R) :=
  18769*u^4*w^4-8698*u^3*w^4-83356*u^3*w^3+8792*u^2*w^4-53655*u^2*w^3+142394*u^2*w^2
  -8698*u*w^4-53655*u*w^3+155379*u*w^2-110446*u*w+18769*w^4-83356*w^3+142394*w^2-110446*w+33614

theorem reciprocal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    φ (reciprocal a b) = reciprocal (φ a) (φ b) := by
  simp only [reciprocal,map_add,map_mul,map_sub,map_pow,map_ofNat]

theorem fifth_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    φ (fifth a b) = fifth (φ a) (φ b) := by
  simp only [fifth,map_add,map_mul,map_sub,map_pow,map_ofNat,map_neg]

theorem fifth_sign [CharP K 29] (h : fifth u v = 0) : u^5 = -1 := by
  have hh : (29:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 29
  have hn : (195:K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K 29 195).mp (by decide))
  apply mul_left_cancel₀ hn
  unfold fifth at h
  linear_combination -h + (-1271*u^4+4683*u^3*v+280*u^3-5488*u^2*v^2+2548*u^2*v+
    280*u^2+2401*u*v^3-5488*u*v^2+4683*u*v-1271*u)*hh

variable [CharP (ResidueField O) 29]

theorem integral (hu : Red O u t) (hc : constraint u v = 0) : v ∈ O := by
  by_contra hn
  have hv : v ≠ 0 := fun h => hn (h.symm ▸ O.zero_mem)
  have he : reciprocal u v⁻¹ = 0 := by
    unfold reciprocal
    unfold constraint at hc
    field_simp
    linear_combination hc
  have hr : Red O (reciprocal u v⁻¹) (reciprocal t 0) := by
    obtain ⟨a,ha,ha'⟩ := hu
    obtain ⟨b,hb,hb'⟩ := Red.reciprocal hn
    refine ⟨reciprocal a b,?_,?_⟩
    · change O.subtype (reciprocal a b) = _
      rw [reciprocal_map,← ha,← hb]
      rfl
    rw [reciprocal_map,ha',hb']
  have hh := hr.of_eq_zero he
  norm_num [reciprocal] at hh
  exact (by decide : ¬29 ∣ 33614) ((CharP.cast_eq_zero_iff (ResidueField O) 29 33614).mp
    (by exact_mod_cast hh))

theorem signs (hu : Red O u t) (h : constraint u v = 0) (hg : fifth u v = 0)
    (ht : t^6 = -1) : False := by
  obtain ⟨s,hv⟩ := Red.exists_of_mem (integral hu h)
  have hr : Red O (fifth u v) (fifth t s) := by
    obtain ⟨a,ha,ha'⟩ := hu
    obtain ⟨b,hb,hb'⟩ := hv
    refine ⟨fifth a b,?_,?_⟩
    · change O.subtype (fifth a b) = _
      rw [fifth_map,← ha,← hb]
      rfl
    rw [fifth_map,ha',hb']
  have hh := fifth_sign (hr.of_eq_zero hg)
  have he : t = 1 := by linear_combination t*hh-ht
  rw [he,one_pow] at hh
  have hn : (2:ResidueField O) ≠ 0 := by
    exact_mod_cast Good.natCast_nonzero (K := ResidueField O) (p := 29) (by decide : 0 < 2) (by decide)
  exact hn (by linear_combination hh)

end J2.SixPair
