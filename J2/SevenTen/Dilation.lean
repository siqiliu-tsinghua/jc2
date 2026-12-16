module

public import J2.SevenTen.Formal

/-! # Transporting the four nonvanishing conditions through a single dilation -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Formal
open Polynomial Good

variable {K : Type*} [Field K] {f g k : K[X]} {m n q : ℕ}

theorem high_dilate (d : K) (n : ℕ) (p : K[X]) :
    high n (dilate d p) = dilate d (high n p) := by
  ext i
  rw [coeff_dilate,coeff_high,coeff_high,coeff_dilate]
  split <;> simp

theorem mix_dilate (d : K) (a b c : ℤ) (p q : K[X]) :
    mix a b c (dilate d p) (dilate d q) = dilate d (mix a b c p q) := by
  simp only [mix,map_mul,map_add,dilate_X,dilate_C,derivative_dilate]
  ring

theorem first_dilate (d : K) (k : K[X]) :
    first (dilate d k) = dilate d (first k) := by
  simp only [first,← map_pow,high_dilate,mix_dilate]

theorem part_dilate (d : K) (f k : K[X]) :
    part (dilate d f) (dilate d k) = dilate d (part f k) := by
  simp only [part,← map_pow,first_dilate,← map_mul,high_dilate]

theorem second_dilate (d : K) (f k : K[X]) :
    second (dilate d f) (dilate d k) = dilate d (second f k) := by
  simp only [second,← map_pow,high_dilate,first_dilate,part_dilate,mix_dilate,map_add]

theorem obstruction_dilate (d : K) (f k : K[X]) :
    obstruction (dilate d f) (dilate d k) = obstruction f k * d^37 := by
  simp only [obstruction,first_dilate,second_dilate,← map_mul,← map_pow,coeff_dilate]
  ring

theorem dilate_segment (h : Segment m n q f g) (d : K) :
    Segment m n q (dilate d f) (dilate d g) := by
  refine ⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],?_⟩
  rw [← bracket_eq,bracket_dilate,bracket_eq]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_dilate,X_pow_dvd_iff.mp h.gap i hi,zero_mul]

theorem dilate_exact {d : K} (hd : d ≠ 0) (f : K[X]) :
    (dilate d f).natDegree = f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  refine natDegree_eq_of_le_of_coeff_ne_zero (dilate_degree _ _) ?_
  rw [coeff_dilate,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ hd)

/-- The four quantities needed for all reverse diagrams, collected so
the reduction to the residue field is performed only once. -/
structure Nonzero {R : Type*} [CommRing R] (f k : R[X]) : Prop where
  nu : k.coeff 2 ≠ 0
  square : (k^2).coeff 3 ≠ 0
  direction : (first k).coeff 18 ≠ 0
  last : obstruction f k ≠ 0

theorem Nonzero.scale {d : K} (h : Nonzero (dilate d f) (dilate d k)) :
    Nonzero f k := by
  obtain ⟨ha,hb,hc,he⟩ := h
  rw [coeff_dilate] at ha
  rw [← map_pow,coeff_dilate] at hb
  rw [first_dilate,coeff_dilate] at hc
  rw [obstruction_dilate] at he
  exact ⟨left_ne_zero_of_mul ha,left_ne_zero_of_mul hb,
    left_ne_zero_of_mul hc,left_ne_zero_of_mul he⟩

theorem Nonzero.reduce {A : ValuationSubring K} {E : Type*} [Field E]
    {F H : Polynomial A} {d : K} (φ : A →+* E)
    (hF : F.map A.subtype = dilate d f) (hH : H.map A.subtype = dilate d k)
    (h : Nonzero (F.map φ) (H.map φ)) : Nonzero f k := by
  obtain ⟨ha,hb,hc,he⟩ := h
  rw [coeff_map] at ha
  rw [← Polynomial.map_pow,coeff_map] at hb
  rw [first_map,coeff_map] at hc
  rw [obstruction_map] at he
  apply Nonzero.scale (d := d)
  rw [← hF,← hH]
  refine ⟨?_,?_,?_,?_⟩
  · rw [coeff_map]
    exact fun h => ha (by rw [A.subtype_injective (h.trans (map_zero A.subtype).symm),map_zero])
  · rw [← Polynomial.map_pow,coeff_map]
    exact fun h => hb (by rw [A.subtype_injective (h.trans (map_zero A.subtype).symm),map_zero])
  · rw [first_map,coeff_map]
    exact fun h => hc (by rw [A.subtype_injective (h.trans (map_zero A.subtype).symm),map_zero])
  · rw [obstruction_map]
    exact fun h => he (by rw [A.subtype_injective (h.trans (map_zero A.subtype).symm),map_zero])

end J2.SevenTen.Formal
