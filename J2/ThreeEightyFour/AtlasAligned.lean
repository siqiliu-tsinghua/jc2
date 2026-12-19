module

public import J2.ThreeEightyFour.AtlasRatioRows

/-! # Matching the two proportionality constants at the corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem corner_ratio (hh : X*band hor (-3) U = C e*band hor (-4) S) :
    (border U).coeff 3 = e*(border S).coeff 4 := by
  have he := congrArg (fun p : K[X] => p.coeff (3+1)) hh
  change (X*band hor (-3) U).coeff (3+1) = (C e*band hor (-4) S).coeff (3+1) at he
  rw [coeff_X_mul,coeff_C_mul] at he
  rw [← band_border,← band_border]
  exact he

theorem Pieces.corner_ne [IsAlgClosed K] (h : Pieces P Q S U V D z v d) : (border S).coeff 4 ≠ 0 := by
  obtain ⟨t,ht,hs⟩ := h.s_lead
  rw [← band_border]
  change (band hor (-4) S).coeff 4 ≠ 0
  rw [hs,coeff_C_mul,spike,coeff_X_pow_mul']
  simp [ht]

structure Aligned (f g j k : K[X]) (e : K) : Prop where
  nonzero : f ≠ 0
  one : X*g = C e*f
  two : X*j = C e*g
  three : 3*X*k = C e*j

theorem aligned_of (hf : f ≠ 0) (hh : X*g = C e*f) {p q : K[X]}
    (hs : g^2 = f*p) (hc : g^3 = 3*f^2*q) : Aligned f g p q e := by
  refine ⟨hf,hh,?_,?_⟩
  · apply mul_left_cancel₀ hf
    linear_combination g*hh - X*hs
  · apply mul_left_cancel₀ (pow_ne_zero 2 hf)
    linear_combination g^2*hh - X*hc + C e*f*hs

variable [CharZero K] [IsAlgClosed K]

theorem Pieces.border_ratio (h : Pieces P Q S U V D z v d) (he : e ≠ 0)
    (hh : X*band hor (-3) U = C e*band hor (-4) S) :
    X*border U = C e*border S := by
  have hc := corner_ratio hh
  have hu : border U ≠ 0 := by
    intro hz
    rw [hz,coeff_zero] at hc
    exact (mul_ne_zero he h.corner_ne) hc.symm
  have hs : border S ≠ 0 := by rw [h.start,bud_eq]; exact pow_ne_zero _ (twig_ne _ _)
  have ht : border U^3 = 3*border S^2*border D := by
    apply mul_left_cancel₀ (by norm_num : (4:K[X]) ≠ 0)
    linear_combination h.cube
  have hd : (border U).natDegree+1 ≤ (border S).natDegree := by
    have hi : (border U).natDegree ≤ 7 := border_degree h.seven
    rw [h.start,bud_eq,natDegree_pow,twig_degree]
    omega
  obtain ⟨a,_,ha⟩ := ratio_from_cube hs hu hd
    (by rw [ht]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (by rw [h.start]; exact bud_limit h.zn h.vn h.diff)
  have hl := congrArg (fun p : K[X] => p.coeff (3+1)) ha
  simp only [coeff_X_mul,coeff_C_mul,hc] at hl
  have : e = a := mul_right_cancel₀ h.corner_ne hl
  exact this.symm ▸ ha

theorem Pieces.aligned (h : Pieces P Q S U V D z v d) :
    ∃ e : K, e ≠ 0 ∧
      Aligned (band hor (-4) S) (band hor (-3) U) (band hor (-2) V) (band hor (-1) D) e ∧
      Aligned (border S) (border U) (border V) (border D) e := by
  obtain ⟨e,he,hh⟩ := h.front_ratio
  obtain ⟨t,ht,hs⟩ := h.s_lead
  refine ⟨e,he,aligned_of ?_ hh h.lead_square h.lead_cube,
    aligned_of ?_ (h.border_ratio he hh) h.square ?_⟩
  · rw [hs]
    exact mul_ne_zero (C_ne_zero.mpr ht) (spike_ne _)
  · rw [h.start,bud_eq]
    exact pow_ne_zero _ (twig_ne _ _)
  · apply mul_left_cancel₀ (by norm_num : (4:K[X]) ≠ 0)
    linear_combination h.cube

end J2.ThreeEightyFour.Atlas
