module

public import J2.TwentyFour396.Reduce
public import J2.TwentyFour396.Clock
import J2.Poles.Rescale
import J2.Poles.NestedSplit

/-! # Normalizing the heavy orbit and marking the residue of the light one -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Opposite GD Poles IsLocalRing

variable {K : Type*} [Field K] {f L S : K[X]} {w a t : K}

def pair (a w : K) : K[X] := (X^3-C a)^7*(X^3-C (a*w))

private theorem rescale_pair (ht : t ≠ 0) (w : K) :
    scaled t 24 (pair (t^3) w) = Site.column w := by
  have he : Good.dilate t (X : K[X]) = C t*X := by
    change (X : K[X]).comp _ = _
    rw [X_comp]
  have hc (a : K) : Good.dilate t (C a) = C a := by
    change (C a).comp _ = _
    rw [C_comp]
  have hd : Good.dilate t (pair (t^3) w) = C (t^24)*Site.column w := by
    simp only [pair,Site.column,map_mul,map_pow,map_sub,hc,he]
    ring
  rw [scaled,hd,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ht),map_one,one_mul]

open scoped Classical

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem orbit_pair (ho : Orbits f L 3 0) (hf : f.Monic) (hl : masses L = [7,1]) :
    ∃ a w : K, a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ f = pair a w ∧
      L.rootMultiplicity a = 7 ∧ L.rootMultiplicity (a*w) = 1 := by
  have hm : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  obtain ⟨a,ha,ha'⟩ := (masses_mem L).mp (show 7 ∈ masses L by simp [hl])
  obtain ⟨b,hb,hb'⟩ := (masses_mem L).mp (show 1 ∈ masses L by simp [hl])
  have hn (x : K) (hx : x ∈ L.roots.toFinset) : x ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hx))
  have hab : a ≠ b := by rintro rfl; omega
  have he : a*(b/a) = b := mul_div_cancel₀ _ (hn a ha)
  refine ⟨a,b/a,hn _ ha,div_ne_zero (hn _ hb) (hn _ ha),fun h =>
    hab (by rwa [h,mul_one] at he),?_,ha',by rw [he,hb']⟩
  have hL : L = (X-C a)^7*(X-C b) := by
    have hd : L.natDegree = 8 := by rw [← masses_total,hl]; rfl
    have h₁ := pow_rootMultiplicity_dvd L a
    have h₂ := pow_rootMultiplicity_dvd L b
    rw [ha'] at h₁
    rw [hb',pow_one] at h₂
    have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    have hu := (monic_X_sub_C a).pow 7
    have hv := monic_X_sub_C b
    exact eq_of_monic_of_dvd_of_natDegree_le (hu.mul hv) hm (hc.pow_left.mul_dvd h₁ h₂)
      (by rw [hd,hu.natDegree_mul hv]; simp)
  rw [ho.split,hL,pair,he,pow_zero,one_mul,map_mul,map_pow,map_sub,map_sub,expand_X,
    expand_C,expand_C]

variable {P Q H : Plane K} {J z : K}

theorem Stage.sites (h : Stage P Q H f L J z) :
    ∃ (a w : K) (A : ValuationSubring K), a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      unitLeading (col H) = pair a w ∧ L.rootMultiplicity a = 7 ∧
        L.rootMultiplicity (a*w) = 1 ∧ CharP (ResidueField A) 43 ∧ Good.Red A w 4 := by
  obtain ⟨a,w,ha,hw,ho,hf,h₁,h₂⟩ :=
    orbit_pair h.orbits (unit_monic (h.split.col_ne h.tie.bp)) h.orders
  obtain ⟨S,hS,_⟩ := (h.toFace.chart h.site (by decide)).clock h.tie h.cut h.split
  obtain ⟨T,hT⟩ := clock_unit (unit_clock hS)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
  have hn : t ≠ 0 := by rintro rfl; simp [← ht] at ha
  have hh := scaled_clock hn hT 24
  rw [hf,← ht,rescale_pair hn] at hh
  obtain ⟨A,hA,hr⟩ := Site.place (Site.clock hh hw ho)
  exact ⟨a,w,A,ha,hw,ho,hf,h₁,h₂,hA,hr⟩

end J2.TwentyFour396
