module

public import J2.ThreeEightyFour.AtlasVariation

/-! # The homogeneous second variation after a shear -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

/-- Only the positive coefficients are needed in the second equation. -/
def secondRow (A B T D E F : K[X]) :=
  B*derivative E-2*derivative B*E+2*A*derivative F-derivative A*F-3*derivative T*D

structure Lower (q : ℕ) (A D P T F : K[X]) : Prop where
  dp : P.natDegree ≤ 9-q
  dt : T.natDegree ≤ 16
  df : F.natDegree ≤ q+16
  t₀ : T.coeff 0 = 0
  nonzero : P ≠ 0 ∨ T ≠ 0 ∨ F ≠ 0
  short : (delta A (variation 2 A P) T).natDegree ≤ 14
  equation : (secondRow A (variation 2 A P) T D (variation 3 D P) F).natDegree ≤ 0

variable [CharZero K]

theorem lower_of_spectrum (h : Spectrum A B T D E F G J u L a c)
    (hq : q = 6 ∨ q = 7) (ma : A.Monic) (da : A.natDegree = 2*q)
    (db : B.natDegree ≤ q+8) (dt : T.natDegree = 16) (df : F.natDegree ≤ q+16)
    (hd : (delta A B T).natDegree ≤ 14) :
    ∃ P T F, Lower q A D P T F := by
  let v := (minor A B D E).coeff (4*q)/2
  have hz : (minor A B D (E-C v*A)).coeff (4*q) = 0 := by
    rw [show minor A B D (E-C v*A) = minor A B D E-C (2*v)*A^2 by
      simp only [minor,map_mul,map_ofNat]; ring,coeff_sub,coeff_C_mul]
    have ha : (A^2).coeff (4*q) = 1 := by
      rw [show 4*q = (A^2).natDegree by rw [natDegree_pow,da]; omega]
      exact (ma.pow 2).coeff_natDegree
    rw [ha,mul_one]
    unfold v
    ring
  have h' := h.shear v
  obtain ⟨P,dp,hp⟩ := tilt_parameter h' da db hq hz
  obtain ⟨hb,he⟩ := variation_eq h' hp
  let T' := T-C (T.coeff 0)
  have dn : T'.natDegree = 16 := by
    unfold T'
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,dt]; decide),dt]
  refine ⟨P,T',F-C v*B,dp,dn.le,?_,?_,.inr (.inl ?_),?_,?_⟩
  · compute_degree; omega
  · simp [T',coeff_sub]
  · exact ne_zero_of_natDegree_gt (show 0 < T'.natDegree by omega)
  · rw [← hb,show delta A B T' = delta A B T-4*A*C (T.coeff 0) by unfold delta T'; ring]
    exact (natDegree_sub_le ..).trans (max_le hd (by compute_degree; omega))
  · rw [← hb,← he,secondRow,show derivative T' = derivative T by simp [T'],h'.two,
      natDegree_neg,natDegree_C]

theorem lower_zoom (h : Spectrum A B T D E F G J u L a c)
    (hq : q = 6 ∨ q = 7) (da : A.natDegree = 2*q)
    (db : B.natDegree ≤ q+8) (dt : T.natDegree = 16) (df : F.natDegree ≤ q+16)
    (hd : (delta A B T).natDegree ≤ 14) {s b v : K}
    (hs : s ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) (ma : (zoom s b A).Monic) :
    ∃ P T F, Lower q (zoom s b A) (zoom s v D) P T F :=
  lower_of_spectrum (h.zoomed hs hb hv) hq ma (zoom_exact hs hb da)
    ((zoom_degree ..).trans db) (zoom_exact hs hb dt) ((zoom_degree ..).trans df)
    ((zoom_delta s b).trans hd)

end J2.ThreeEightyFour.Atlas
